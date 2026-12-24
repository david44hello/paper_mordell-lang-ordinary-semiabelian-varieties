# Cryptographic Timestamp Proof — paper_mordell-lang-ordinary-semiabelian-varieties (v3)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_mordell-lang-ordinary-semiabelian-varieties (v3)`
- **Proof Package Generated:** `2026-12-24 17:06:27 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `487c00be49be27672e14f5f601e57c6f64d186490252737c1b964ab84b5e094e`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 17:06:21 UTC** (signed by DigiCert, serial `0xD45CCBF20AA35073325DAD4B4EA1935E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 17:06 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `mordell_lang_ordinary_semiabelian_varieties_v3.pdf` | 429,619 | `2127415a879c5c162ce576a24369a375812f7c92a64a135db659b477876bf16a` |
| `mordell_lang_ordinary_semiabelian_varieties_v3.tex` | 44,908 | `01d50a98e9524c9114ca3f0e68583f170512a4c67a9fa2c16fd84f17d8d1205c` |
| `mordell_lang_ordinary_semiabelian_varieties_v3_source.zip` | 15,623 | `9b6b8c96c6765986dc1270fe095c3d941141f9cd427c41aa37f0be42a1fb47f5` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `487c00be49be27672e14f5f601e57c6f64d186490252737c1b964ab84b5e094e`) at **`2026-12-24 17:06:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `mordell_lang_ordinary_semiabelian_varieties_v3.pdf.tsr` certifies `mordell_lang_ordinary_semiabelian_varieties_v3.pdf` (SHA-256 `2127415a879c5c162ce576a24369a375812f7c92a64a135db659b477876bf16a`) at **`2026-12-24 17:06:21 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `487c00be49be27672e14f5f601e57c6f64d186490252737c1b964ab84b5e094e`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `mordell_lang_ordinary_semiabelian_varieties_v3.pdf.ots` certifies `mordell_lang_ordinary_semiabelian_varieties_v3.pdf` (SHA-256 `2127415a879c5c162ce576a24369a375812f7c92a64a135db659b477876bf16a`) — **Pending Bitcoin confirmation — submitted 2026-12-24 17:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25607701
- **GitHub:** https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v3
- **Wayback Machine** (`https://zenodo.org/records/25607701`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties/tree/v3`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_mordell-lang-ordinary-semiabelian-varieties`): `accepted` -> https://archive.softwareheritage.org/browse/origin/directory/?origin_url=https%3A%2F%2Fgithub.com%2Fdavid44hello%2Fpaper_mordell-lang-ordinary-semiabelian-varieties (Save request status: accepted)

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `mordell_lang_ordinary_semiabelian_varieties_v3.pdf` and `mordell_lang_ordinary_semiabelian_varieties_v3.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
