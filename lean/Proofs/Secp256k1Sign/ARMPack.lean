import Proofs.Secp256k1Sign.Pack
import Proofs.Secp256k1Sign.ARMResidueReplay
import Proofs.Secp256k1Sign.ARMCopyLinked

namespace Crypto.Secp256k1.Sign.ARM64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.P256.ModAdd.ARM64 (WriteBlock)
open ECDH.ARM64 (Reads run_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

def packCode := fetchWords 808 ++ storeWords 744
def selectCode := qualify false ++ pick
def sWords (s : State) := readLimbs s.mem (s.sp + 808#64)

attribute [local irreducible] runDecoded

structure Packed (s t : State) : Prop where
  slot : Stored s.mem t.mem (s.sp + 744#64) (sWords s).value
  words : limbs t = sWords s
  pc : t.pc = s.pc + 24#64
  live : t.status = .Running
  stack : t.sp = s.sp
  valid : t.readReg64 .x22 = s.readReg64 .x22
  winner : t.readReg64 .x23 = s.readReg64 .x23
  output : t.readReg64 .x21 = s.readReg64 .x21
  counter : t.readReg64 .x24 = s.readReg64 .x24
  pool : t.readReg64 .x26 = s.readReg64 .x26
  platform : t.readReg64 .x18 = s.readReg64 .x18

theorem pack_effect (s : State) (live : s.status = .Running)
    (read : Reads s.mem (s.sp + 808#64)) (write : WriteBlock s.mem (s.sp + 744#64)) :
    Packed s (runDecoded packCode s) := by
  let u := runDecoded (fetchWords 808) s
  have f : limbs u = sWords s ∧ Kept 12 s u := fetch_effect s 808 read
  have d := store_effect 744 u (by rw [f.2.memory,f.2.stack];exact write)
  have value : limbs u = sWords s := f.1
  rw [packCode,run_append]
  change Packed s (runDecoded (storeWords 744) u)
  have mem := d.memory
  rw [f.2.memory,f.2.stack,value] at mem
  constructor
  · exact store_limbs mem
  · have same (j : BitVec 5) (ne : j ≠ 15#5) := d.saved j ne
    rw [← value]
    unfold limbs
    rw [show (runDecoded (storeWords 744) u).readReg64 .x9 = u.readReg64 .x9 from same 9 (by decide),
      show (runDecoded (storeWords 744) u).readReg64 .x10 = u.readReg64 .x10 from same 10 (by decide),
      show (runDecoded (storeWords 744) u).readReg64 .x11 = u.readReg64 .x11 from same 11 (by decide),
      show (runDecoded (storeWords 744) u).readReg64 .x12 = u.readReg64 .x12 from same 12 (by decide)]
  · rw [d.pc,f.2.pc,BitVec.add_assoc];rfl
  · exact d.live.trans (f.2.live.trans live)
  · exact d.stack.trans f.2.stack
  · exact (d.saved 22 (by decide)).trans (f.2.saved 22 (by decide) (by decide))
  · exact (d.saved 23 (by decide)).trans (f.2.saved 23 (by decide) (by decide))
  · exact (d.saved 21 (by decide)).trans (f.2.saved 21 (by decide) (by decide))
  · exact (d.saved 24 (by decide)).trans (f.2.saved 24 (by decide) (by decide))
  · exact (d.saved 26 (by decide)).trans (f.2.saved 26 (by decide) (by decide))
  · exact (d.saved 18 (by decide)).trans (f.2.saved 18 (by decide) (by decide))

end Crypto.Secp256k1.Sign.ARM64
