import Proofs.Secp256k1Sign.X86Pad
import Proofs.Secp256k1Sign.X86Literal
import Proofs.Secp256k1Sign.X86Init
import Proofs.Secp256k1Sign.X86Store
import Proofs.Secp256k1Sign.X86KeyCopy

namespace Crypto.Secp256k1.Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.Baseline (Authority)
open ECDH.X86_64 (DataGrants data_grants_append parentTrace)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (dataEvents DataPermitted data_grants_of_events localAccesses loadWord execute_append)

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Secp256k1.PublicKey (orderWords)

open ECDH.X86_64 (trace_append)

def constantsCode :=
  ((((storeOne ++ loadLiteral .square) ++ loadLiteral .x) ++ loadLiteral .y) ++ loadLiteral .z) ++ initHeader

def seedBlock := (((storeWords 456 ++ seedPad) ++ SeedWrite.emit) ++ copyKey) ++ constantsCode

theorem seed_block_bytes (os) : span os 58 79 = seedBlock := by
  cases os <;> decide +kernel

theorem seed_block_replay {os base s a} (pc : s.rip = base + 0xdb#64)
    (code : BoundCode os base a s) (data : DataGrants a seedBlock s) (live : (runOps seedBlock s).ms = none) :
    LinkedReplay (family os base) a s (parentTrace seedBlock s) (runOps seedBlock s) := by
  have check := block_checked os (off := 0xdb) (by decide +kernel) (seed_block_bytes os)
  exact fragment_replay check pc code.loaded code.rights data live

end Crypto.Secp256k1.Sign.X86_64
