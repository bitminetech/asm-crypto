import Proofs.Secp256k1PublicKey.X86Linked
import Proofs.Secp256k1PointAffine.X86Arguments
import Proofs.X86_64.Memory64

namespace Crypto.Secp256k1.PublicKey.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (addressArgument)
open PublicKeyImage.X86_64 (mulSite mulTarget affineSite affineTarget)

set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

inductive Child where
  | multiply
  | affine

def Child.arguments : Child → List Instr
  | .multiply => [addressArgument .rdx .rsp 128 8, addressArgument .rsi .rsp 0 4,
      addressArgument .rdi .rsp 32 5]
  | .affine => [addressArgument .rdi .rsp 128 8, addressArgument .rsi .rsp 224 8]

def Child.offset : Child → Nat
  | .multiply => 258
  | .affine => 280

def Child.site : Child → Nat
  | .multiply => mulSite
  | .affine => affineSite

def Child.target : Child → Nat
  | .multiply => mulTarget
  | .affine => affineTarget

def Child.call (c : Child) : Instr := ⟨.call (.rel (BitVec.ofNat 64 (c.target - c.site - 5))), 5⟩

def Child.outOffset : Child → Nat
  | .multiply => 128
  | .affine => 224

def Child.firstOffset : Child → Nat
  | .multiply => 0
  | .affine => 128

def Child.prepared (c : Child) (s : Cpu) : Cpu := execute c.arguments s

def Child.entered (c : Child) (s : Cpu) : Cpu := X86.step c.call (c.prepared s)

theorem child_call_images :
    span 66 4 = Child.multiply.arguments ++ [Child.multiply.call] ∧
    span 70 3 = Child.affine.arguments ++ [Child.affine.call] := by
  decide +kernel

structure ChildArgs (c : Child) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 c.site
  stack : t.regs.get .rsp = s.regs.get .rsp
  first : t.regs.get (match c with | .multiply => .rsi | .affine => .rdi) = s.regs.get .rsp + BitVec.ofNat 64 c.firstOffset
  result : t.regs.get (match c with | .multiply => .rdx | .affine => .rsi) = s.regs.get .rsp + BitVec.ofNat 64 c.outOffset
  second : c = .multiply → t.regs.get .rdi = s.regs.get .rsp + 32#64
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
    simp (config := {decide := true}) [Child.prepared, Child.arguments, Child.offset, Child.site, Child.outOffset,
      Child.firstOffset, execute, Crypto.Secp256k1.PointAffine.X86_64.move_state,
      Crypto.Secp256k1.PointAffine.X86_64.address_state, Crypto.Secp256k1.PointAffine.X86_64.withArgument,
      live, Regs.get_set_ne, pc, mulSite, affineSite, BitVec.add_assoc]

structure ChildEntered (c : Child) (base : Val) (s t : Cpu) : Prop where
  pc : t.rip = base + BitVec.ofNat 64 c.target
  link : t.mem.readSize .q (t.regs.get .rsp) = base + BitVec.ofNat 64 (c.site + 5)
  stack : t.regs.get .rsp = s.regs.get .rsp - 8#64
  first : t.regs.get (match c with | .multiply => .rsi | .affine => .rdi) = s.regs.get .rsp + BitVec.ofNat 64 c.firstOffset
  result : t.regs.get (match c with | .multiply => .rdx | .affine => .rsi) = s.regs.get .rsp + BitVec.ofNat 64 c.outOffset
  second : c = .multiply → t.regs.get .rdi = s.regs.get .rsp + 32#64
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
  · cases c
    · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans args.first
    · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans args.first
  · cases c
    · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdx)).trans args.result
    · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)).trans args.result
  · intro h
    exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rdi)).trans (args.second h)
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbx)).trans args.output
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rbp)).trans args.scalar
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r12)).trans args.index
  · exact (Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .r15)).trans args.pool

end Crypto.Secp256k1.PublicKey.X86_64
