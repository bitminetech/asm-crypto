import Proofs.KzgFrInverse.X86Entry
import Proofs.KzgFrMul.X86Call

namespace Crypto.Kzg.FrInverse.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (lea_stack)

inductive ProductSite where
  | square | multiply

def ProductSite.offset : ProductSite → Nat
  | .square => 0xa1
  | .multiply => 0xc8

def ProductSite.right : ProductSite → Nat
  | .square => 0
  | .multiply => 32

def ProductSite.preparation (site : ProductSite) : List Instr :=
  [⟨.lea .q .rdi { base := some .rsp }, 4⟩,
   ⟨.lea .q .rsi { base := some .rsp }, 4⟩,
   ⟨.lea .q .rdx { base := some .rsp, disp := BitVec.ofNat 64 site.right }, if site.right = 0 then 4 else 5⟩]

def ProductSite.callOffset (site : ProductSite) : Nat := site.offset + if site.right = 0 then 12 else 13

def ProductSite.instruction (site : ProductSite) : Instr :=
  ⟨.call (.rel (BitVec.ofInt 64 (x86MultiplyDelta - (site.callOffset + 5)))), 5⟩

theorem ProductSite.exact (site : ProductSite) :
    [powerAt site.offset, powerAt (site.offset + 4), powerAt (site.offset + 8), powerAt site.callOffset] =
      (site.preparation ++ [site.instruction]).map some := by
  cases site <;> decide +kernel

def ProductSite.prepare (site : ProductSite) (s : Cpu) : Cpu := execute site.preparation s

def ProductSite.callee (site : ProductSite) (s : Cpu) : Cpu := step site.instruction (site.prepare s)

theorem ProductSite.preparation_effect (site : ProductSite) (s : Cpu) (live : s.ms = none) :
    let p := site.prepare s
    p.regs.get .rdi = s.regs.get .rsp ∧ p.regs.get .rsi = s.regs.get .rsp ∧
      p.regs.get .rdx = s.regs.get .rsp + BitVec.ofNat 64 site.right ∧
      p.regs.get .rsp = s.regs.get .rsp ∧ p.mem = s.mem ∧ p.ms = none ∧
      p.rip = s.rip + BitVec.ofNat 64 (site.callOffset - site.offset) := by
  cases site <;> simp (config := {decide := true}) [ProductSite.prepare, ProductSite.preparation,
    ProductSite.offset, ProductSite.right, ProductSite.callOffset, execute, lea_stack, live, BitVec.add_assoc]

theorem ProductSite.callee_effect (site : ProductSite) {base : Val} (s : Cpu)
    (pc : s.rip = powerBase base + BitVec.ofNat 64 site.offset) (live : s.ms = none)
    (target : canonical (productBase base) = true) :
    let p := site.prepare s
    site.callee s = {p with
      mem := p.mem.writeSize .q (s.regs.get .rsp - 8#64)
        (powerBase base + BitVec.ofNat 64 (site.callOffset + 5))
      regs := p.regs.set .rsp (s.regs.get .rsp - 8#64)
      rip := productBase base} := by
  let p := site.prepare s
  have ready := site.preparation_effect s live
  have callPC : p.rip = powerBase base + BitVec.ofNat 64 site.callOffset := by
    change (site.prepare s).rip = _
    rw [ready.2.2.2.2.2.2, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    have identity := Nat.add_sub_of_le (show site.offset ≤ site.callOffset from Nat.le_add_right _ _)
    rw [identity]
  have rel : p.rip + 5#64 + BitVec.ofInt 64 (x86MultiplyDelta - (site.callOffset + 5)) = productBase base := by
    rw [callPC, productBase, BitVec.add_assoc, BitVec.add_assoc]
    have fix : BitVec.ofNat 64 site.callOffset + (5#64 + BitVec.ofInt 64 (x86MultiplyDelta - (site.callOffset + 5))) =
        BitVec.ofInt 64 x86MultiplyDelta := by cases site <;> decide +kernel
    rw [fix]
  have next : p.rip + 5#64 = powerBase base + BitVec.ofNat 64 (site.callOffset + 5) := by
    rw [callPC, BitVec.add_assoc, ← BitVec.ofNat_add]
  unfold ProductSite.callee ProductSite.instruction
  rw [step_call_rel _ ready.2.2.2.2.2.1 (by rw [rel]; exact target), rel, next, ready.2.2.2.1]
  rfl

end Crypto.Kzg.FrInverse.X86_64
