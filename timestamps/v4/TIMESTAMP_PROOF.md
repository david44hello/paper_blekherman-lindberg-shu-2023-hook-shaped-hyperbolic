# Cryptographic Timestamp Proof — paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic (v4)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic (v4)`
- **Proof Package Generated:** `2026-12-23 03:40:26 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `b81a0f9a6db534760a1bd1866717cb2ec07a1829df449ab6f4a50b5a59534bca`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-23 03:40:20 UTC** (signed by DigiCert, serial `0x953893D07E078DF54561D44182C6B34E`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-23 03:40 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `bls_082_v4_frozen.pdf` | 721,906 | `a46dd39c0a0d6ae3839500cee572f384e3ad62e8e9238434b0bd5d3459b3d868` |
| `bls_082_v4.tex` | 112,829 | `70e0d250181c83b260dcb1881a3a3311517d9299eb27e1b8a26cb16518d1159e` |
| `bls_082_v4_source.zip` | 34,857 | `d85ef8292b123b91f5f80191e5d496cb7cdf1fec966db7e2d26546d2d492fcfe` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `b81a0f9a6db534760a1bd1866717cb2ec07a1829df449ab6f4a50b5a59534bca`) at **`2026-12-23 03:40:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `bls_082_v4_frozen.pdf.tsr` certifies `bls_082_v4_frozen.pdf` (SHA-256 `a46dd39c0a0d6ae3839500cee572f384e3ad62e8e9238434b0bd5d3459b3d868`) at **`2026-12-23 03:40:20 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `b81a0f9a6db534760a1bd1866717cb2ec07a1829df449ab6f4a50b5a59534bca`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `bls_082_v4_frozen.pdf.ots` certifies `bls_082_v4_frozen.pdf` (SHA-256 `a46dd39c0a0d6ae3839500cee572f384e3ad62e8e9238434b0bd5d3459b3d868`) — **Pending Bitcoin confirmation — submitted 2026-12-23 03:40 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://doi.org/10.5281/zenodo.25550742
- **GitHub:** https://github.com/david44hello/paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic/tree/v4
- **Wayback Machine** (`https://doi.org/10.5281/zenodo.25550742`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic/tree/v4`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_blekherman-lindberg-shu-2023-hook-shaped-hyperbolic`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `bls_082_v4_frozen.pdf` and `bls_082_v4_frozen.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
