import Proofs.KzgEvaluate.ARMHitCopy
import Proofs.KzgEvaluate.HitLayout
namespace Crypto.Kzg.Evaluate.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
variable {c d : Context} {s t u v : State} {k : Site} {i : Nat} {op : Field} {x y : Fr}

open Crypto.Kzg.BatchInverse (scaled)
open Crypto.P256.ModAdd.ARM64 (ReadBlock)

open Crypto.Kzg.BatchInverse (Stored stored_transfer)

def hitEvents (s : State) := decodedEvents hitCopy s
def hitJumpAt : Nat := 168

theorem AtIndex.input (h : AtIndex c s i (scanChoice true)) :
    polyAddr s = (slot c.req.input i).base := by
  rw [polyAddr,h.indexEq,h.running.regs.poly,scaled]
  rfl

structure Selected (c : Context) (s t : State) (i : Nat) (es : List (InstructionObservation)) : Prop where
  path : c.Path s es t
  result : residue (view t) c.req.result = residue (view s) (slot c.req.input i).base
  running : Running c t
  pc : t.pc = c.base + BitVec.ofNat 64 hitJumpAt

theorem select_checked (h : AtIndex c s i (scanChoice true)) (hi : i < 4096) :
    Selected c s (runDecoded hitCopy s) i (hitEvents s) := by
  have r := h.running
  have a := r.active.ready
  have l := a.layout
  have arg := (l.inputs hi).2
  have read : ReadBlock s.mem (polyAddr s) := by rw [h.input];exact a.readable arg
  have ok := hit_effect s (by rw [h.input];exact arg.valid)
    (by rw [r.regs.dest];exact l.result.valid)
    (by rw [h.input,r.regs.dest];exact l.hitApart hi) read r.write_dest
  have path : c.Path s (hitEvents s) (runDecoded hitCopy s) :=
    segment fragments.hitCopyOK h.pc a.code (ok.live.trans r.live)
  have result : Stored c.req.dest (view s) (view (runDecoded hitCopy s))
      (residue (view s) (slot c.req.input i).base) := by
    unfold view
    rw [ok.memory,h.input,r.regs.dest]
    exact BatchInverse.stored_limbs s.mem c.req.dest l.result.valid rfl
      (Crypto.P256.ModAdd.ARM64.readLimbs s.mem (slot c.req.input i).base)
  have active := r.active.output path result.frame
  have saved : Registers c.entry (runDecoded hitCopy s) :=
    ⟨ok.stack.trans r.regs.stack,
      (ok.stable 19#5 (by decide)).trans r.regs.dest,
      (ok.stable 21#5 (by decide)).trans r.regs.point,
      (ok.stable 20#5 (by decide)).trans r.regs.poly,
      (ok.stable 22#5 (by decide)).trans r.regs.roots,
      (ok.stable 23#5 (by decide)).trans r.regs.factors,
      (ok.stable 24#5 (by decide)).trans r.regs.inverse⟩
  refine ⟨path,result.result,⟨active,saved,ok.live.trans r.live,r.mulCode⟩,?_⟩
  rw [ok.pc,h.pc,BitVec.add_assoc]
  rfl

theorem select_pair (h : AtIndex c s i (scanChoice true)) (g : AtIndex d t i (scanChoice true))
    (same : Public c d) (hi : i < 4096) :
    ∃ u v es, Selected c s u i es ∧ Selected d t v i es ∧ es.length ≤ 30 := by
  have pc : s.pc = t.pc := by rw [h.pc,g.pc,same.base]
  have dest : s.readReg64 .x19 = t.readReg64 .x19 :=
    h.running.regs.dest.trans ((congrArg Request.result same.req).trans g.running.regs.dest.symm)
  have addr : polyAddr s = polyAddr t := by rw [h.input,g.input,same.req]
  have pub : hitEvents s = hitEvents t ∧ (hitEvents s).length ≤ 30 := by
    have sp := h.running.regs.stack.trans ((congrArg Stack.low same.stack).trans g.running.regs.stack.symm)
    have read : ReadBlock s.mem (polyAddr s) := by
      rw [h.input]
      exact h.running.active.ready.readable (h.running.active.ready.layout.inputs hi).2
    have read' : ReadBlock t.mem (polyAddr t) := by
      rw [g.input]
      exact g.running.active.ready.readable (g.running.active.ready.layout.inputs hi).2
    rw [hitEvents,hitEvents,hit_events s read h.running.write_dest,hit_events t read' g.running.write_dest,
      pc,addr,dest,sp]
    exact ⟨rfl,by change 7 ≤ 30;decide⟩
  refine ⟨_,runDecoded hitCopy t,_,select_checked h hi,?_,pub.2⟩
  rw [pub.1]
  exact select_checked g hi

end Crypto.Kzg.Evaluate.ARM64
