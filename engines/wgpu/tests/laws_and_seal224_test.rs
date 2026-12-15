//! General-purpose 7-law physical descriptor & IMP-9 224 B incremental scene-pack
//! seal verification tests for `denserender_wgpu`.

use denserender_wgpu::hwm1_oracle::{
    ss_seal_commit_range, ss_seal_init, ss_seal_pack_224, ss_seal_patch_toggle, ss_seal_verify,
    ss_seal_verify_224, VerifyStatus, DEFAULT_SCENE_SEAL_KEY, SS_SEAL_224_BYTES,
    SS_SEAL_DOMAIN_SCENE,
};
use denserender_wgpu::state::{
    load_consts, verify_scene_pack_seal224, AbelesLawDescriptor, BraggLawDescriptor,
    KubelkaMunkLawDescriptor, MurrayLawDescriptor, PhysicalLawDescriptors, PlanckRteLawDescriptor,
    Sphere144LawDescriptor, WulffLawDescriptor, SUPPORTED_PHYSICAL_LAWS,
};
use std::path::PathBuf;
use std::process::Command;

#[test]
fn test_all_7_physical_law_descriptors_and_negative_controls() {
    assert_eq!(SUPPORTED_PHYSICAL_LAWS.len(), 7);
    let laws = PhysicalLawDescriptors {
        abeles: Some(AbelesLawDescriptor {
            n_high: 1.54,
            n_low: 1.38,
            d_high_nm: 92.0,
            d_low_nm: 128.0,
            incidence_rad: 0.42,
        }),
        bragg: Some(BraggLawDescriptor {
            n_high: 1.80,
            n_low: 1.35,
            design_wavelength_nm: 550.0,
            periods: 12,
            incidence_rad: 0.25,
        }),
        km: Some(KubelkaMunkLawDescriptor {
            k_over_s: 0.35,
            optical_thickness_sd: 2.40,
            bg_reflectance: 0.12,
        }),
        murray: Some(MurrayLawDescriptor {
            cost_exponent_alpha: 2.0,
            daughter_flow_split: 0.50,
        }),
        wulff: Some(WulffLawDescriptor {
            gamma_100: [1.0, 1.0, 1.0],
            ratio_110: 1.15,
            ratio_111: 1.05,
        }),
        planck_rte: Some(PlanckRteLawDescriptor {
            temperature_k: 2800.0,
            kappa_a: 1.40,
            kappa_s: 0.60,
            path_length_m: 0.40,
        }),
        sphere144: Some(Sphere144LawDescriptor {
            node_idx: 50,
            stereo_baseline_m: 1.0,
            mobius_w1: 1,
        }),
    };
    assert!(laws.validate().is_ok());
    assert_eq!(laws.active_names().len(), 7);

    // Negative controls: reject out-of-range physical parameters
    let mut bad_planck = laws.clone();
    bad_planck.planck_rte.as_mut().unwrap().temperature_k = -50.0;
    assert!(bad_planck.validate().is_err());

    let mut bad_sphere = laws.clone();
    bad_sphere.sphere144.as_mut().unwrap().node_idx = 144;
    assert!(bad_sphere.validate().is_err());

    let mut bad_km = laws.clone();
    bad_km.km.as_mut().unwrap().bg_reflectance = 1.5;
    assert!(bad_km.validate().is_err());
}

#[test]
fn test_ss_seal_224_incremental_o_changed_undo_and_exhaustive_tamper() {
    let mut payload = vec![0u8; 4096];
    for (i, b) in payload.iter_mut().enumerate() {
        *b = ((i * 37 + 11) & 0xff) as u8;
    }

    let mut vault = ss_seal_init(&payload, SS_SEAL_DOMAIN_SCENE, 1, &DEFAULT_SCENE_SEAL_KEY);
    assert!(ss_seal_verify(&vault, 1));
    let seal_e1 = ss_seal_pack_224(&vault);
    assert_eq!(seal_e1.len(), SS_SEAL_224_BYTES);
    let r1 = ss_seal_verify_224(&seal_e1, &payload, SS_SEAL_DOMAIN_SCENE, 1, &DEFAULT_SCENE_SEAL_KEY);
    assert!(r1.ok && r1.status == VerifyStatus::Verified);

    // O(changed) range commit of 14 bytes (touches only 2-3 carriers out of 586!)
    let mut mutated = payload.clone();
    let patch_bytes = [0xde, 0xad, 0xbe, 0xef, 0x42, 0x17, 0x99, 0x01, 0x23, 0x45, 0x67, 0x89, 0xab, 0xcd];
    mutated[512..512 + patch_bytes.len()].copy_from_slice(&patch_bytes);

    let patch = ss_seal_commit_range(&mut vault, 1, 2, 512, &patch_bytes).expect("range commit ok");
    assert!(patch.entries.len() <= 3, "O(changed) touched {} carriers", patch.entries.len());
    assert!(ss_seal_verify(&vault, 2));

    // Must match fresh from-scratch seal at epoch 2 bit-for-bit!
    let seal_e2_inc = ss_seal_pack_224(&vault);
    let fresh_e2 = ss_seal_init(&mutated, SS_SEAL_DOMAIN_SCENE, 2, &DEFAULT_SCENE_SEAL_KEY);
    let seal_e2_fresh = ss_seal_pack_224(&fresh_e2);
    assert_eq!(seal_e2_inc, seal_e2_fresh);

    // Exact involutory undo restores epoch 1 seal bit-for-bit (memcmp == 0)
    ss_seal_patch_toggle(&mut vault, &patch).expect("undo ok");
    assert!(ss_seal_verify(&vault, 1));
    assert_eq!(ss_seal_pack_224(&vault), seal_e1);

    // Redo restores epoch 2 seal bit-for-bit
    ss_seal_patch_toggle(&mut vault, &patch).expect("redo ok");
    assert!(ss_seal_verify(&vault, 2));
    assert_eq!(ss_seal_pack_224(&vault), seal_e2_inc);

    // Exhaustive 1,792/1,792 single-bit tamper rejection on 224 B seal
    let mut caught = 0usize;
    for byte_idx in 0..SS_SEAL_224_BYTES {
        for bit in 0..8 {
            let mut altered = seal_e1;
            altered[byte_idx] ^= 1u8 << bit;
            let res = ss_seal_verify_224(&altered, &payload, SS_SEAL_DOMAIN_SCENE, 1, &DEFAULT_SCENE_SEAL_KEY);
            if !res.ok && res.status == VerifyStatus::Altered {
                caught += 1;
            }
        }
    }
    assert_eq!(caught, SS_SEAL_224_BYTES * 8);
}

#[test]
fn test_python_scene_builder_rust_seal224_and_7_laws_parity() {
    let manifest_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let repo_root = manifest_dir.parent().unwrap().parent().unwrap();
    let builder = repo_root.join("src").join("scene_builder.py");
    let tmp_scene = std::env::temp_dir().join("denserender_w22_test_scene");
    let _ = std::fs::remove_dir_all(&tmp_scene);

    let out = Command::new("python3")
        .arg(&builder)
        .args([
            "build",
            "--preset",
            "smoke-fast",
            "--particles",
            "240",
            "--frames",
            "12",
            "--laws",
            "all",
            "--out",
            tmp_scene.to_str().unwrap(),
        ])
        .output()
        .expect("run scene_builder.py");
    assert!(out.status.success(), "scene_builder failed: {}", String::from_utf8_lossy(&out.stderr));

    // Load into Rust Consts and verify all 7 general-purpose laws parsed cleanly
    let c = load_consts(tmp_scene.to_str().unwrap());
    assert_eq!(c.laws.active_names().len(), 7);
    assert!(c.laws.validate().is_ok());

    // Verify Python-produced seal224.bin bit-exact in Rust!
    let res = verify_scene_pack_seal224(tmp_scene.to_str().unwrap(), 1).expect("verify seal224");
    assert!(res.ok && res.status == VerifyStatus::Verified, "python->rust seal224 mismatch: {:?}", res);
    assert_eq!(res.seal_bytes, 224);

    // Negative control: alter 1 byte in particles.bin -> Rust verify_scene_pack_seal224 rejects!
    let p_path = tmp_scene.join("particles.bin");
    let mut pb = std::fs::read(&p_path).unwrap();
    pb[0] ^= 0x01;
    std::fs::write(&p_path, &pb).unwrap();
    let bad = verify_scene_pack_seal224(tmp_scene.to_str().unwrap(), 1).expect("verify altered");
    assert!(!bad.ok && bad.status == VerifyStatus::Altered);

    let _ = std::fs::remove_dir_all(&tmp_scene);
}
