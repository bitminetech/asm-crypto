import Proofs.KzgFft.RISCVReturned
import Proofs.KzgVerifyCellKzgProofBatch.TotalBounds
import Proofs.KzgVerifyCellKzgProofBatch.RISCVSumPair

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (observations)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : CPU}

open Crypto.Kzg.FrAdd Crypto.Kzg.FrAdd.RISCV64
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Keccak256 (byteLength)

structure AccessAt (base : Address) (cpu : CPU) : Prop where
  code : Crypto.P256.ModAdd.RISCV64.Linked.Loaded riscvInstructions base cpu.mem
  baseAligned : base.toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  resultAligned : (cpu.reg 12#5).toNat % 8 = 0
  leftAligned : (cpu.reg 10#5).toNat % 8 = 0
  rightAligned : (cpu.reg 11#5).toNat % 8 = 0
  modulusAligned : (constantAddr base).toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  separateCode : (resultRegion cpu).Disjoint (codeRegion base)
  separateModulus : (resultRegion cpu).Disjoint (modulusRegion base)
  left : ∀ p, (leftRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  right : ∀ p, (rightRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  modulus : Readable (modulusRegion base) cpu.mem
  constantsMatch : readLimbs cpu.mem (constantAddr base) = modulusWords
  executable : cpu.mem.canExec base (byteLength riscvInstructions + 2) = true
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  returnSuffix : ∀ i : Fin 2, cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
    riscvFetchSuffix[i.val]!.toBitVec

def AccessAt.invoke {base : Address} (r : AccessAt base s)
    (pc : s.pc = base)
    (b : Totals.Bounds s.mem (s.reg 10) (s.reg 11) (s.reg 12)) :
    Crypto.Kzg.FrAdd.RISCV64.Invocation base :=
  ⟨s,pc,r.code,r.baseAligned,r.stackAligned,r.returnAligned,r.resultAligned,r.leftAligned,
    r.rightAligned,r.modulusAligned,r.codeValid,b.validResult,r.separateCode,r.separateModulus,
    ⟨b.validLeft,r.left⟩,⟨b.validRight,r.right⟩,r.modulus,r.constantsMatch,r.executable,
    r.writable,b.freeLeft,b.freeRight,r.returnSuffix,b.left,b.right⟩

attribute [local irreducible] args located launch result

theorem Visit.bounds (h : Visit c l v p y u i s) :
    Totals.Bounds (launch c s).mem
      ((launch c s).reg 10) ((launch c s).reg 11) ((launch c s).reg 12) := by
  obtain ⟨a,b,d,_⟩ := h.fields
  rw [a,b,d]
  exact h.operands.bounds h.fetch.bank.room h.space.1 rfl h.space.2.2

theorem Visit.site (h : Visit c l v p y u i s)
    (r : AccessAt (target c) (launch c s)) : Site c l v p y u i s := by
  have pc : (launch c s).pc = target c := by unfold launch target; rfl
  exact ⟨h,r.invoke pc h.bounds,rfl⟩

#print axioms AccessAt.invoke
#print axioms Visit.bounds
#print axioms Visit.site
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Sum
