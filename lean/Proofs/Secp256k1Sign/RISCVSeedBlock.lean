import Proofs.Secp256k1Sign.RISCVPad
import Proofs.Secp256k1Sign.RISCVLiteral
import Proofs.Secp256k1Sign.RISCVInit
import Proofs.Secp256k1Sign.RISCVStore
import Proofs.Secp256k1Sign.RISCVKeyReplay

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations_append DataGrants dataGrants_append observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.Poly1305.RISCV64 (CodeGrants)
open AES128GHASH.RV64 (LoadRegs load_be_grants)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

def constantsCode :=
  ((((storeOne ++ loadLiteral .square) ++ loadLiteral .x) ++ loadLiteral .y) ++ loadLiteral .z) ++ initHeader

def seedBlock := (storeWords 456 2 2 ++ SeedWrite.emit) ++ seedPad

def eraseSlots : List Op :=
  [scalar (.store .double 0 2 128) 2,
   scalar (.store .double 0 2 136) 2,
   scalar (.store .double 0 2 144) 2,
   scalar (.store .double 0 2 152) 2,
   scalar (.store .double 0 2 160) 2,
   scalar (.store .double 0 2 168) 2,
   scalar (.store .double 0 2 176) 2,
   scalar (.store .double 0 2 184) 2]

theorem seed_block_bytes : span 257 69 = seedBlock := by
  decide +kernel

theorem seed_block_replay {base : Addr} {s : CPU} (pc : s.pc = base + 0x382#64)
    (code : BoundCode base s) (data : DataGrants seedBlock s) :
    Replay (program base) s (observations seedBlock s) (runOps seedBlock s) := by
  have check := block_checked base (off := 0x382) (by decide +kernel) seed_block_bytes
  exact fragment_replay check pc code.loaded code.exec data

theorem constants_block_bytes : span 333 65 = constantsCode := by
  decide +kernel

theorem constants_block_replay {base : Addr} {s : CPU} (pc : s.pc = base + 0x4a6#64)
    (code : BoundCode base s) (data : DataGrants constantsCode s) :
    Replay (program base) s (observations constantsCode s) (runOps constantsCode s) := by
  have check := block_checked base (off := 0x4a6) (by decide +kernel) constants_block_bytes
  exact fragment_replay check pc code.loaded code.exec data

theorem erase_block_bytes : span 444 8 = eraseSlots := by
  decide +kernel

theorem erase_block_replay {base : Addr} {s : CPU} (pc : s.pc = base + 0x602#64)
    (code : BoundCode base s) (data : DataGrants eraseSlots s) :
    Replay (program base) s (observations eraseSlots s) (runOps eraseSlots s) := by
  have check := block_checked base (off := 0x602) (by decide +kernel) erase_block_bytes
  exact fragment_replay check pc code.loaded code.exec data

end Crypto.Secp256k1.Sign.RISCV64
