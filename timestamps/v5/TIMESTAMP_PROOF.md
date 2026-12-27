# Cryptographic Timestamp Proof — paper_mordell-lang-ordinary-semiabelian-varieties (v5)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mordell-lang-ordinary-semiabelian-varieties (v5)`
- **Proof Package Generated:** `2026-12-27 09:10:32 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3f6c15f16e3a4fee9c59e7d06d4a0341e6335f47f9f825ba858f842224023b90`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-27 09:10:26 UTC** (signed by DigiCert, serial `0xA6618A9B22970B2A67EA2AB21F32BFEE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-27 09:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `mordell_lang_ordinary_semiabelian_varieties_v5.pdf` | 539,709 | `162cbd9f4748764f9bb91b51765b16cb0f09bb2b8fda28ad9ad6cbb85d60d1eb` |
| `mordell_lang_ordinary_semiabelian_varieties_v5.tex` | 61,532 | `2e8a379155a918da6ded446d07e6266f73c15e70b509ca51e5114eec3996c163` |
| `mordell_lang_ordinary_semiabelian_varieties_v5_source.zip` | 103,962 | `fcd7a0415b18b8441eb30e6a69539893d11f717fba50e9f208564ee4a81af0d5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3f6c15f16e3a4fee9c59e7d06d4a0341e6335f47f9f825ba858f842224023b90`) at **`2026-12-27 09:10:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `mordell_lang_ordinary_semiabelian_varieties_v5.pdf.tsr` certifies `mordell_lang_ordinary_semiabelian_varieties_v5.pdf` (SHA-256 `162cbd9f4748764f9bb91b51765b16cb0f09bb2b8fda28ad9ad6cbb85d60d1eb`) at **`2026-12-27 09:10:26 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3f6c15f16e3a4fee9c59e7d06d4a0341e6335f47f9f825ba858f842224023b90`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `mordell_lang_ordinary_semiabelian_varieties_v5.pdf.ots` certifies `mordell_lang_ordinary_semiabelian_varieties_v5.pdf` (SHA-256 `162cbd9f4748764f9bb91b51765b16cb0f09bb2b8fda28ad9ad6cbb85d60d1eb`) — **Pending Bitcoin confirmation — submitted 2026-12-27 09:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25680512
- **GitHub:** https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v5
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25680512`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Wayback Machine** (`https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v5`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_mordell-lang-ordinary-semiabelian-varieties (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `mordell_lang_ordinary_semiabelian_varieties_v5.pdf` and `mordell_lang_ordinary_semiabelian_varieties_v5.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
