# Cryptographic Timestamp Proof — paper_rank6-big-image (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_rank6-big-image (v2)`
- **Proof Package Generated:** `2026-12-27 08:55:33 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `91c44ab347db2676f92150c898816debff31da5a03cb696ecb55fd8cf0073ac3`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 08:55:27 UTC** (signed by DigiCert, serial `0xA164879836AE7C5A28B4525EEF60E7E8`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 08:55 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `rank6_big_image_v2.pdf` | 685,538 | `06b92ddf63a181b26ed87f553a36cac625d59db0ff9436971e6ee3bfe67d588e` |
| `rank6_big_image_v2.tex` | 125,808 | `f1f19f469bda90ff95ae4b0ae2102065650a4b5468ffd090b8d696aaa4cc87cd` |
| `rank6_big_image_v2_source.zip` | 41,728 | `29b8ff1586a1b046d1ef7cb4c69190e08891781cc3b16218d3f0b0fd5c624732` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `91c44ab347db2676f92150c898816debff31da5a03cb696ecb55fd8cf0073ac3`) at **`2026-12-27 08:55:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `rank6_big_image_v2.pdf.tsr` certifies `rank6_big_image_v2.pdf` (SHA-256 `06b92ddf63a181b26ed87f553a36cac625d59db0ff9436971e6ee3bfe67d588e`) at **`2026-12-27 08:55:27 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `91c44ab347db2676f92150c898816debff31da5a03cb696ecb55fd8cf0073ac3`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `rank6_big_image_v2.pdf.ots` certifies `rank6_big_image_v2.pdf` (SHA-256 `06b92ddf63a181b26ed87f553a36cac625d59db0ff9436971e6ee3bfe67d588e`) — **Pending Bitcoin confirmation — submitted 2026-12-27 08:55 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25679729
- **GitHub:** https://github.com/david44hello/paper_rank6-big-image/tree/v2
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25679729`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_rank6-big-image/tree/v2`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_rank6-big-image`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_rank6-big-image (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `rank6_big_image_v2.pdf` and `rank6_big_image_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
