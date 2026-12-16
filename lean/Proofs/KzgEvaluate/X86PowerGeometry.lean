import Proofs.KzgEvaluate.X86Finalize
namespace Crypto.Kzg.Evaluate.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (DataGrants step_add_operand)
open Crypto.X86_64 (DataByte)
variable {c d : Context} {s t u v : Cpu} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.Kzg.BatchInverse.X86_64 (ReadWord)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

open Crypto.P256.ModAdd.ARM64 (writeLimbs wordAt)
open Crypto.HMACSHA256.ARM64 (writeWords)

open Crypto.Kzg.BatchInverse (Scratch)
open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.FrPow.X86_64 (inputArea exponentInput outputArea totalStack)
abbrev Context.powBase (c : Context) := BatchInverse.X86_64.Inversion.powerAt c.inv

theorem Context.power_target (c : Context) : receiver c.adx c.base .power = c.powBase := by
  simp only [Context.powBase,BatchInverse.X86_64.Inversion.powerAt,
    FrPow.X86_64.Inverse.powerBase,Context.inv,Context.child,batch,
    BatchInverse.X86_64.receiver,receiver,BitVec.add_assoc]
  cases c.adx <;> rfl

theorem Launch.powSrc (h : Launch c .power s t) : inputArea t = c.req.point := by
  rw [inputArea,h.left,first,h.start.regs.point];rfl

theorem Launch.powExp (h : Launch c .power s t) : exponentInput t = acc c.frame := by
  rw [exponentInput,h.right,second,h.start.regs.stack];rfl

theorem Launch.powOut (h : Launch c .power s t) : outputArea t = temp c.frame := by
  rw [outputArea,h.dest,third,h.start.regs.stack];rfl

theorem Launch.powScratch (h : Launch c .power s t) : Scratch c.frame (totalStack t) := by
  rw [totalStack,h.stack]
  exact Scratch.below h.active.ready.layout.good (by change 200 + 8 ≤ 400;decide)

theorem Launch.powInput (h : Launch c .power s t) (v : PowerInput c.req c.frame (view s) x) :
    PowerInput c.req c.frame (view t) x := by
  have l := h.active.ready.layout
  have pt := (l.inputs (i := 0) (by decide)).1
  exact ⟨(scalar_same pt.valid rfl (fun p hp => h.store p (fun hit => pt.above p ⟨hp,hit⟩))).trans v.input,
    (scalar_same l.accumulator.valid rfl (fun p hp => h.store p (fun hit =>
      l.accumulator.above p ⟨hp,hit⟩))).trans v.exponent⟩

theorem Launch.powShared (h : Launch c .power s t) {p : Address}
    (hit : (totalStack t).Contains p ∨ (outputArea t).Contains p) :
    c.frame.area.Contains p ∧ ¬(inputArea t).Contains p ∧ ¬(exponentInput t).Contains p := by
  have l := h.active.ready.layout
  have pt := (l.inputs (i := 0) (by decide)).1
  rw [h.powOut] at hit
  rw [h.powSrc,h.powExp]
  rcases hit with h₁ | h₂
  · have below := h.powScratch.inside p h₁
    exact ⟨l.child p below,fun e => pt.above p ⟨e,below⟩,fun e => l.accumulator.above p ⟨e,below⟩⟩
  · exact ⟨l.good.blocks.2.2.2.1 p h₂,fun e => (l.locals (a := c.req.point)
      (fun _ hp => .inl (.inl hp))).1 p ⟨h₂,e⟩,fun e => l.split p ⟨h₂,e⟩⟩

theorem Launch.powDistinct (h : Launch c .power s t) : (totalStack t).Disjoint (outputArea t) := by
  rw [h.powOut]
  exact fun p hp => h.active.ready.layout.temporary.above p ⟨hp.2,h.powScratch.inside p hp.1⟩

end Crypto.Kzg.Evaluate.X86_64
