import Proofs.Secp256k1Sign.Pack
import Proofs.Secp256k1Sign.X86ResidueReplay
import Proofs.Secp256k1Sign.X86CopyLinked

namespace Crypto.Secp256k1.Sign.X86_64
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open X86
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Poly1305.X86_64 (execute_append)

set_option maxRecDepth 24000
set_option maxHeartbeats 3600000

def packCode := fetchWords 808 ++ storeWords 744
def selectCode := qualify ++ pick
def sWords (s : Cpu) := readLimbs (byteView s.mem) (s.regs.get .rsp + 808#64)

attribute [local irreducible] runOps

structure Packed (s t : Cpu) : Prop where
  slot : Stored (byteView s.mem) (byteView t.mem) (s.regs.get .rsp + 744#64) (sWords s).value
  words : limbs t = sWords s
  pc : t.rip = s.rip + 64#64
  live : t.ms = none
  stack : t.regs.get .rsp = s.regs.get .rsp
  valid : t.regs.get .rbp = s.regs.get .rbp
  winner : t.regs.get .r12 = s.regs.get .r12
  output : t.regs.get .r14 = s.regs.get .r14
  counter : t.regs.get .r13 = s.regs.get .r13
  pool : t.regs.get .r15 = s.regs.get .r15

theorem pack_effect (s : Cpu) (live : s.ms = none) :
    Packed s (runOps packCode s) := by
  let u := runOps (fetchWords 808) s
  have f : Fetched s u 808 := fetch_effect s 808 live
  have d := store_effect 744 u f.live
  have st := f.saved .rsp (by decide) (by decide) (by decide) (by decide)
  have value : limbs u = sWords s := f.words
  rw [packCode,execute_append]
  change Packed s (runOps (storeWords 744) u)
  have mem := d.memory
  rw [f.memory,st,value] at mem
  constructor
  · exact store_limbs mem
  · rw [← value];simp only [limbs,d.saved]
  · rw [d.pc,f.pc,BitVec.add_assoc];rfl
  · exact d.live
  all_goals simp only [d.saved]
  · exact st
  · exact f.saved .rbp (by decide) (by decide) (by decide) (by decide)
  · exact f.saved .r12 (by decide) (by decide) (by decide) (by decide)
  · exact f.saved .r14 (by decide) (by decide) (by decide) (by decide)
  · exact f.saved .r13 (by decide) (by decide) (by decide) (by decide)
  · exact f.saved .r15 (by decide) (by decide) (by decide) (by decide)

end Crypto.Secp256k1.Sign.X86_64
