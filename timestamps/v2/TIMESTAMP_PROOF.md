# Cryptographic Timestamp Proof — paper_subgroups-cat0-groups-tits-alternative (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_subgroups-cat0-groups-tits-alternative (v2)`
- **Proof Package Generated:** `2026-12-26 07:25:28 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e79d15b4a686e08f30966afff85c25379cc79de6287ca7fad35163de81c10f61`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 07:25:21 UTC** (signed by DigiCert, serial `0xD5C82D56FE9FD29BC40269F231C2DEEE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 07:25 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `subgroups_cat0_groups_tits_alternative_v2.pdf` | 626,558 | `11c47400a00ed3b9daab78558d9f8432ba321c31a0e19a95740cd777f9ea746e` |
| `subgroups_cat0_groups_tits_alternative_v2.tex` | 116,293 | `9c3919e0b87fdd6c91cc43ef175a76d685ea1ec2f2cdce170ac636a786bd0579` |
| `subgroups_cat0_groups_tits_alternative_v2_source.zip` | 35,648 | `48bb33d187ea3f64df63f278489d704462c7f401473d3731935d36f10196828e` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e79d15b4a686e08f30966afff85c25379cc79de6287ca7fad35163de81c10f61`) at **`2026-12-26 07:25:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `subgroups_cat0_groups_tits_alternative_v2.pdf.tsr` certifies `subgroups_cat0_groups_tits_alternative_v2.pdf` (SHA-256 `11c47400a00ed3b9daab78558d9f8432ba321c31a0e19a95740cd777f9ea746e`) at **`2026-12-26 07:25:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e79d15b4a686e08f30966afff85c25379cc79de6287ca7fad35163de81c10f61`) — **Pending Bitcoin confirmation — submitted 2026-12-26 07:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `subgroups_cat0_groups_tits_alternative_v2.pdf.ots` certifies `subgroups_cat0_groups_tits_alternative_v2.pdf` (SHA-256 `11c47400a00ed3b9daab78558d9f8432ba321c31a0e19a95740cd777f9ea746e`) — **Pending Bitcoin confirmation — submitted 2026-12-26 07:25 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25649034
- **GitHub:** https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25649034`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_subgroups-cat0-groups-tits-alternative`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_subgroups-cat0-groups-tits-alternative (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `subgroups_cat0_groups_tits_alternative_v2.pdf` and `subgroups_cat0_groups_tits_alternative_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
