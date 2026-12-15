import Proofs.Secp256k1PointMul.X86Blocks
import Proofs.Secp256k1PointAdd.X86Invoke
import Proofs.Secp256k1PointDouble.X86Invoke
import Proofs.P256PointAffine.X86Arguments
import Proofs.X86_64.Memory64

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte Event ScalarForm)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants localAccesses operationChecked operation_checked
  execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open PointMulImage.X86_64 (instructions doubleSite addSite doubleTarget addTarget)

set_option maxRecDepth 20000
set_option maxHeartbeats 11500000

inductive Child where
  | double
  | add

def Child.arguments : Child → List Instr
  | .double => doubleArguments
  | .add => addArguments

def Child.offset : Child → Nat
  | .double => 286
  | .add => 300

def Child.site : Child → Nat
  | .double => doubleSite
  | .add => addSite

def Child.target : Child → Nat
  | .double => doubleTarget
  | .add => addTarget

def Child.call : Child → Instr
  | .double => callDouble
  | .add => callAdd

def Child.inOffset : Child → Val
  | .double => 0
  | .add => 96

def Child.outReg : Child → GPR
  | .double => .rsi
  | .add => .rdx

def Child.outOffset : Child → Nat
  | .double => 96
  | .add => 0

def Child.prepared (c : Child) (s : Cpu) : Cpu := execute c.arguments s

def Child.entered (c : Child) (s : Cpu) : Cpu := X86.step c.call (c.prepared s)

private abbrev addr := Crypto.P256.PointLoad.X86_64.addressArgument

theorem argument_code :
    doubleArguments = [addr .rdi .rsp 0 4, addr .rsi .rsp 96 5] ∧
    addArguments = [addr .rdi .rsp 96 5, addr .rsi .rdi 96 4,
      addr .rdx .rsp 0 4] := by decide +kernel

structure ChildArgs (c : Child) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 c.site
  stack : t.regs.get .rsp = s.regs.get .rsp
  first : t.regs.get .rdi = s.regs.get .rsp + c.inOffset
  result : t.regs.get c.outReg = s.regs.get .rsp + BitVec.ofNat 64 c.outOffset
  second : c = .add → t.regs.get .rsi = s.regs.get .rsp + 192#64
  output : t.regs.get .rbx = s.regs.get .rbx
  scalar : t.regs.get .rbp = s.regs.get .rbp
  index : t.regs.get .r12 = s.regs.get .r12
  pool : t.regs.get .r15 = s.regs.get .r15
  live : t.ms = none
  memory : t.mem = s.mem

theorem Child.args (c : Child) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 c.offset) (live : s.ms = none) :
    ChildArgs c base s (c.prepared s) := by
  cases c <;> constructor <;>
    simp (config := {decide := true}) [Child.prepared, Child.arguments, Child.offset, Child.site, Child.outReg, Child.inOffset, Child.outOffset,
      argument_code.1, argument_code.2, execute, Crypto.P256.PointAffine.X86_64.move_state,
      Crypto.P256.PointAffine.X86_64.address_state, Crypto.P256.PointAffine.X86_64.withArgument,
      live, Regs.get_set_ne, pc, doubleSite, addSite, BitVec.add_assoc]

structure ChildEntered (c : Child) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 c.target
  link : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (c.site + 5)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  first : t.regs.get .rdi = s.regs.get .rsp + c.inOffset
  result : t.regs.get c.outReg = s.regs.get .rsp + BitVec.ofNat 64 c.outOffset
  second : c = .add → t.regs.get .rsi = s.regs.get .rsp + 192#64
  output : t.regs.get .rbx = s.regs.get .rbx
  scalar : t.regs.get .rbp = s.regs.get .rbp
  index : t.regs.get .r12 = s.regs.get .r12
  pool : t.regs.get .r15 = s.regs.get .r15
  live : t.ms = none
  memory : t.mem = s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (c.site + 5))

theorem Child.entry (c : Child) {base : Val} {s : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 c.offset) (live : s.ms = none)
    (canonicalTarget : canonical (base + BitVec.ofNat 64 c.target) = true) :
    ChildEntered c base s (c.entered s) := by
  let a := c.prepared s
  have args : ChildArgs c base s a := c.args pc live
  let displacement := BitVec.ofNat 64 (c.target - c.site - 5)
  have call : c.call = ⟨.call (.rel displacement), 5⟩ := by cases c <;> rfl
  have room (c : Child) : BitVec.ofNat 64 (c.site + 5) + BitVec.ofNat 64 (c.target - c.site - 5) =
      BitVec.ofNat 64 c.target := by cases c <;> decide +kernel
  have ret : a.rip + 5#64 = base + BitVec.ofNat 64 (c.site + 5) := by
    rw [args.pc, BitVec.add_assoc, show 5#64 = BitVec.ofNat 64 5 from rfl, ← BitVec.ofNat_add]
  have target : a.rip + 5#64 + displacement = base + BitVec.ofNat 64 c.target := by
    rw [ret, BitVec.add_assoc]
    change base + (BitVec.ofNat 64 (c.site + 5) + BitVec.ofNat 64 (c.target - c.site - 5)) = _
    rw [room c]
  have effect : c.entered s = {a with
      regs := a.regs.set .rsp (s.regs.get .rsp - 8#64),
      mem := s.mem.writeSize .q (s.regs.get .rsp - 8#64) (base + BitVec.ofNat 64 (c.site + 5)),
      rip := base + BitVec.ofNat 64 c.target} := by
    unfold Child.entered
    change X86.step c.call a = _
    rw [call, step_call_rel _ args.live (target.symm ▸ canonicalTarget), target, ret, args.stack, args.memory]
    rfl
  rw [effect]
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, args.live, rfl⟩
  · change (s.mem.writeSize .q (s.regs.get .rsp - 8#64) _).readSize .q ((a.regs.set .rsp _).get .rsp) = _
    rw [Regs.get_set_same]
    exact Crypto.X86_64.read64_write64 _ _ _
  · change (a.regs.set .rsp (s.regs.get .rsp - 8#64)).get .rsp = _
    exact Regs.get_set_same _ _ _
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans args.first
  · exact (Regs.get_set_ne _ _ _ _ (by cases c <;> decide : GPR.rsp ≠ c.outReg)).trans args.result
  · intro h
    exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans (args.second h)
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)).trans args.output
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbp)).trans args.scalar
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r12)).trans args.index
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r15)).trans args.pool

end Crypto.Secp256k1.PointMul.X86_64
