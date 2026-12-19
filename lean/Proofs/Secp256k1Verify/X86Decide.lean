import Proofs.Secp256k1Verify.X86MatchCode

namespace Crypto.Secp256k1.Verify.X86_64
open X86
open Crypto.X86_64 (byteView byteView_write64)
open Crypto.Baseline (Authority)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.ChaCha20.X86_64 renaming execute → runOps
open Crypto.X86_64 (byteView_read64)
open Sign (bit64)
open Crypto.P256.PointLoad.X86_64 (limbs)

structure Decided (s t : Cpu) (b : Bool) : Prop where
  flag : t.regs.get .rbp = bit64 b
  pc : t.rip = s.rip + 45#64
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .rbx = s.regs.get .rbx
  live : t.ms = none


set_option maxHeartbeats 9000000 in
theorem compare_effect (s : Cpu) (live : s.ms = none) (zero : s.regs.get .rbp = 0#64) :
    Decided s (runOps compareR s)
      ((limbs s).value == (readLimbs (byteView s.mem) (s.regs.get .rsp + 544#64)).value) := by
  rw [← difference_zero]
  have allOnes (x : Val) : x &&& 18446744073709551615#64 = x := by bv_kernel
  simp only [compareR,runOps,List.foldl_cons,List.foldl_nil]
  constructor <;> simp (config := {decide := true}) [X86.step,Cpu.stopped,live,
    Cpu.readOperand,Cpu.readMem,Ea.addr,allOnes,Cpu.writeOperand,Cpu.getReg,Cpu.setReg,Cpu.setRip,Cpu.setFlags,Cpu.undefBit,
    Regs.get_set_same,Regs.get_set_ne,BitVec.add_assoc,Cc.eval,Flags.logic,Flags.fromResult,
    Value.isZero,Value.writeView,Value.trunc,Size.mask,fromReg,Ea.offset,zero,limbs,readLimbs,
    byteView_read64,difference,bit64]
  split <;> rfl

end Crypto.Secp256k1.Verify.X86_64
