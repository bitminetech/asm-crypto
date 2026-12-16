import Proofs.KzgEvaluate.RISCVFinalize
namespace Crypto.Kzg.Evaluate.RISCV64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.Keccak256 (byteLength)
open Crypto.Kzg.FrMul (riscvInstructions riscvFetchSuffix)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.X25519.Invert.RISCV64 (Op observations execute scalar)
open Crypto.RISCV64.Linked (fragment_replay)
variable {c d : Context} {s t u v : CPU} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrPow.RISCV64 (sourceArea exponentInput resultArea totalStack)
abbrev Context.powBase (c : Context) := BatchInverse.RISCV64.Inversion.powerAt c.inv

theorem Context.power_target (c : Context) : receiver c.base .power = c.powBase := by
  simp only [Context.powBase,BatchInverse.RISCV64.Inversion.powerAt,
    FrInverse.Qualified.RISCV64.powerBase,Context.inv,Context.child,batch,
    BatchInverse.RISCV64.receiver,receiver,BitVec.add_assoc]
  rfl

theorem Launch.powSrc (h : Launch c .power s t) : sourceArea t = c.req.point := by
  rw [sourceArea,h.left,first,h.start.regs.point];rfl

theorem Launch.powExp (h : Launch c .power s t) : exponentInput t = acc c.frame := by
  rw [exponentInput,h.right,second,h.start.regs.stack];rfl

theorem Launch.powOut (h : Launch c .power s t) : resultArea t = temp c.frame := by
  rw [resultArea,h.dest,third,h.start.regs.stack];rfl

theorem Launch.powScratch (h : Launch c .power s t) : Scratch c.frame (totalStack t) := by
  rw [totalStack,h.stack]
  exact Scratch.slice h.active.ready.layout.good (below := 288) (Nat.le_refl _) (by change 288 ≤ 592;decide)

theorem Launch.powInput (h : Launch c .power s t) (v : PowerInput c.req c.frame (view s) x) :
    PowerInput c.req c.frame (view t) x := by
  have l := h.active.ready.layout
  have pt := (l.inputs (i := 0) (by decide)).1
  exact ⟨(scalar_same pt.valid rfl (fun p hp => h.store p (fun hit => pt.above p ⟨hp,hit⟩))).trans v.input,
    (scalar_same l.accumulator.valid rfl (fun p hp => h.store p (fun hit =>
      l.accumulator.above p ⟨hp,hit⟩))).trans v.exponent⟩

theorem Launch.powShared (h : Launch c .power s t) {p : Address}
    (hit : (totalStack t).Contains p ∨ (resultArea t).Contains p) :
    c.frame.area.Contains p ∧ ¬(sourceArea t).Contains p ∧ ¬(exponentInput t).Contains p := by
  have l := h.active.ready.layout
  have pt := (l.inputs (i := 0) (by decide)).1
  rw [h.powOut] at hit
  rw [h.powSrc,h.powExp]
  rcases hit with h₁ | h₂
  · have below := h.powScratch.inside p h₁
    exact ⟨l.child p below,fun e => pt.above p ⟨e,below⟩,fun e => l.accumulator.above p ⟨e,below⟩⟩
  · exact ⟨l.good.blocks.2.2.2.1 p h₂,fun e => (l.locals (a := c.req.point)
      (fun _ hp => .inl (.inl hp))).1 p ⟨h₂,e⟩,fun e => l.split p ⟨h₂,e⟩⟩

theorem Launch.powDistinct (h : Launch c .power s t) : (totalStack t).Disjoint (resultArea t) := by
  rw [h.powOut]
  exact fun p hp => h.active.ready.layout.temporary.above p ⟨hp.2,h.powScratch.inside p hp.1⟩

end Crypto.Kzg.Evaluate.RISCV64
