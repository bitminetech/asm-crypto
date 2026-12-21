import Proofs.KzgFft.ARMReturned
import Proofs.KzgVerifyCellKzgProofBatch.TotalBounds
import Proofs.KzgVerifyCellKzgProofBatch.ARMSumPair

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (shifted)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {l : Layout} {v : Input} {p : Prefix} {y : Values} {i : Nat}
  {u w s t : State}

open Crypto.Kzg.FrAdd Crypto.Kzg.FrAdd.ARM64
open Crypto.Kzg.FrSub (modulusWords)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

structure AccessAt (base : Address) (cpu : State) : Prop where
  codeLoaded : (FrAdd.ARM64.program base).CodeLoaded cpu.mem
  codeValid : (programRegion base).Valid
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  resultAligned : (cpu.readReg64 .x2).toNat % 8 = 0
  leftAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  rightAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  modulusAligned : (modulusRegion base).base.toNat % 8 = 0
  left : ∀ p, (leftRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  right : ∀ p, (rightRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  constants : Readable (modulusRegion base) cpu.mem
  constantsMatch : readLimbs cpu.mem (modulusRegion base).base = modulusWords
  resultCode : (resultRegion cpu).Disjoint (programRegion base)
  resultModulus : (resultRegion cpu).Disjoint (modulusRegion base)
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true

def AccessAt.invoke {base : Address} (r : AccessAt base s)
    (pc : s.pc = base) (live : s.status = .Running)
    (b : Totals.Bounds s.mem (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x2)) :
    Crypto.Kzg.FrAdd.ARM64.Invocation base :=
  ⟨s,pc,live,r.codeLoaded,r.codeValid,r.alignedStack,r.alignedReturn,r.resultAligned,
    r.leftAligned,r.rightAligned,r.modulusAligned,⟨b.validLeft,r.left⟩,⟨b.validRight,r.right⟩,
    r.constants,r.constantsMatch,b.validResult,r.resultCode,r.resultModulus,r.writable,
    b.freeLeft,b.freeRight,b.left,b.right⟩

attribute [local irreducible] args located launch result

theorem Visit.bounds (h : Visit c l v p y u i s) :
    Totals.Bounds (launch c s).mem
      ((launch c s).readReg64 .x0) ((launch c s).readReg64 .x1) ((launch c s).readReg64 .x2) := by
  obtain ⟨a,b,d,_⟩ := h.fields
  rw [a,b,d]
  exact h.operands.bounds h.fetch.bank.room h.space.1 rfl h.space.2.2

theorem Visit.site (h : Visit c l v p y u i s)
    (r : AccessAt (target c) (launch c s)) : Site c l v p y u i s := by
  have pc : (launch c s).pc = target c := by unfold launch target; rfl
  have live : (launch c s).status = .Running := by
    have eq (z : State) : (Calls.entered call c.base z).status = z.status := rfl
    unfold launch
    rw [eq]
    exact h.ready.1.2.2.2.2.2.2.2.2.2.trans h.fetch.live
  exact ⟨h,r.invoke pc live h.bounds,rfl⟩

#print axioms AccessAt.invoke
#print axioms Visit.bounds
#print axioms Visit.site
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Sum
