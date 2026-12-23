# Cryptographic Timestamp Proof — paper_werner-isotropic-steering-bell (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_werner-isotropic-steering-bell (v4)`
- **Proof Package Generated:** `2026-12-23 04:11:47 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e6292f935e4bd5367bf7614d6986c6cd09513a17620a79a63f80105d853cc3ca`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 04:11:41 UTC** (signed by DigiCert, serial `0x0A1CC44ACBD6EE52C79326C7DB9EF251`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 04:11 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `werner_isotropic_steering_bell_v4_frozen.pdf` | 830,796 | `0a2253b849b5d674a899468ca4d6d5eb65a46d7525283a94c7ba790827912677` |
| `werner_isotropic_steering_bell_v4.tex` | 144,480 | `42b0f2f422ea6de9b7c5e89a865076744f7b44188c6391e04ed8bd719bafdd7d` |
| `werner_isotropic_steering_bell_v4_source.zip` | 47,358 | `639a7fbeb0e99d41c432dc86be22b467caa54a84a6ac2121740e511313855092` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e6292f935e4bd5367bf7614d6986c6cd09513a17620a79a63f80105d853cc3ca`) at **`2026-12-23 04:11:41 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `werner_isotropic_steering_bell_v4_frozen.pdf.tsr` certifies `werner_isotropic_steering_bell_v4_frozen.pdf` (SHA-256 `0a2253b849b5d674a899468ca4d6d5eb65a46d7525283a94c7ba790827912677`) at **`2026-12-23 04:11:41 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e6292f935e4bd5367bf7614d6986c6cd09513a17620a79a63f80105d853cc3ca`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `werner_isotropic_steering_bell_v4_frozen.pdf.ots` certifies `werner_isotropic_steering_bell_v4_frozen.pdf` (SHA-256 `0a2253b849b5d674a899468ca4d6d5eb65a46d7525283a94c7ba790827912677`) — **Pending Bitcoin confirmation — submitted 2026-12-23 04:11 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25551204
- **GitHub:** https://github.com/david44hello/paper_werner-isotropic-steering-bell/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25551204`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_werner-isotropic-steering-bell/tree/v4`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_werner-isotropic-steering-bell`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `werner_isotropic_steering_bell_v4_frozen.pdf` and `werner_isotropic_steering_bell_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
