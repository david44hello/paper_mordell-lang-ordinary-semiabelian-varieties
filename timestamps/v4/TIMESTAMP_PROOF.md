# Cryptographic Timestamp Proof — paper_mordell-lang-ordinary-semiabelian-varieties (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mordell-lang-ordinary-semiabelian-varieties (v4)`
- **Proof Package Generated:** `2026-12-26 07:50:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `35ad5f0d89c067ce3fd8307ac8d259d014b03d5dc54e7449ebf40374704e7f70`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-26 07:50:24 UTC** (signed by DigiCert, serial `0xB2A756A3AD698F3B4E45776376D7522C`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-26 07:50 UTC** (3 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `mordell_lang_ordinary_semiabelian_varieties_v4.pdf` | 460,573 | `f10044b0ebe9fca353c059d8906c12a37d49bfe4ce13b5afd4dd4c29cc440c22` |
| `mordell_lang_ordinary_semiabelian_varieties_v4.tex` | 45,297 | `7f5ce8aa9efc0d2cf4385026c2effa24b9e08e65541e7cadbb9657602d47ea87` |
| `mordell_lang_ordinary_semiabelian_varieties_v4_source.zip` | 15,692 | `9aa3fb24c9f4cb3a168a2e9cad2a98ae1e794c72fd66d917cd527cb094d136dd` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `35ad5f0d89c067ce3fd8307ac8d259d014b03d5dc54e7449ebf40374704e7f70`) at **`2026-12-26 07:50:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `mordell_lang_ordinary_semiabelian_varieties_v4.pdf.tsr` certifies `mordell_lang_ordinary_semiabelian_varieties_v4.pdf` (SHA-256 `f10044b0ebe9fca353c059d8906c12a37d49bfe4ce13b5afd4dd4c29cc440c22`) at **`2026-12-26 07:50:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `35ad5f0d89c067ce3fd8307ac8d259d014b03d5dc54e7449ebf40374704e7f70`) — **Pending Bitcoin confirmation — submitted 2026-12-26 07:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `mordell_lang_ordinary_semiabelian_varieties_v4.pdf.ots` certifies `mordell_lang_ordinary_semiabelian_varieties_v4.pdf` (SHA-256 `f10044b0ebe9fca353c059d8906c12a37d49bfe4ce13b5afd4dd4c29cc440c22`) — **Pending Bitcoin confirmation — submitted 2026-12-26 07:50 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25649589
- **GitHub:** https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25649589`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_mordell-lang-ordinary-semiabelian-varieties (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `mordell_lang_ordinary_semiabelian_varieties_v4.pdf` and `mordell_lang_ordinary_semiabelian_varieties_v4.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
