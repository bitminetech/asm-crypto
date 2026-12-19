import Proofs.P256PointLoad.X86FieldPath
import Proofs.P256PointLoad.OtherParsing

namespace Crypto.P256.PointLoad.X86_64

open Crypto.Ed25519.ScalarMul.X86_64 (reordered)
open X86
open Crypto.X86_64 (byteView)

set_option maxRecDepth 19000
set_option maxHeartbeats 9500000

structure SamePublic {base : Val} (a b : Invocation base) : Prop where
  input : (inputAt a.cpu).base = (inputAt b.cpu).base
  output : (outputAt a.cpu).base = (outputAt b.cpu).base
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  link : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
  key : bytesAt (byteView a.cpu.mem) (inputAt a.cpu).base = bytesAt (byteView b.cpu.mem) (inputAt b.cpu).base

structure PublicAddresses (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rbp = t.regs.get .rbp
  output : s.regs.get .rbx = t.regs.get .rbx
  constants : s.regs.get .r15 = t.regs.get .r15

theorem SamePublic.addresses {base : Val} {a b : Invocation base} (same : SamePublic a b)
    {s t : Cpu} (left : Engine a s) (right : Engine b t) (pc : s.rip = t.rip) : PublicAddresses s t := by
  refine ⟨pc, ?_, left.input.trans (same.input.trans right.input.symm),
    left.output.trans (same.output.trans right.output.symm), left.pool.trans right.pool.symm⟩
  rw [left.stack, right.stack, same.stack]

private theorem argument_public {s t : Cpu} (same : PublicAddresses s t) (arg : ArgumentAddress) :
    argumentValue s arg = argumentValue t arg := by
  cases arg <;> simp [argumentValue, same.pc, same.stack, same.output, same.constants]

theorem child_public (i : Fin 9) {base : Val} {s t : Cpu} (same : PublicAddresses s t)
    (activeA : s.ms = none) (activeB : t.ms = none)
    (pa : s.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (pb : t.rip = base + BitVec.ofNat 64 (argumentOffset i))
    (target : canonical (base + BitVec.ofNat 64 (targetOffset i)) = true) :
    Crypto.P256.ModMul.X86_64.PublicPointers (reordered (entered i s)) (reordered (entered i t)) := by
  have left := enter_call_effect i base s activeA pa target
  have right := enter_call_effect i base t activeB pb target
  refine ⟨?_, left.target.trans ((argument_public same _).trans right.target.symm),
    left.left.trans ((argument_public same _).trans right.left.symm),
    left.right.trans ((argument_public same _).trans right.right.symm),
    left.constants.trans (same.constants.trans right.constants.symm)⟩
  change (entered i s).regs.get .rsp = (entered i t).regs.get .rsp
  rw [left.stack, right.stack, same.stack]

theorem child_public_leaf {s t : Cpu} (pc : s.rip = t.rip)
    (same : Crypto.P256.ModMul.X86_64.PublicPointers (reordered s) (reordered t)) :
    Crypto.AES128CTR.X86_64.PublicRegisters Crypto.Ed25519.ScalarAdd.X86_64.addressRegisters s t := by
  refine ⟨pc, ?_⟩
  intro r member
  simp only [Crypto.Ed25519.ScalarAdd.X86_64.addressRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl
  exacts [same.result, same.left, same.right, same.table, same.stack]

end Crypto.P256.PointLoad.X86_64
