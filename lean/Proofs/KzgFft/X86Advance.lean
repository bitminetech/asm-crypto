import Proofs.KzgFft.X86Motion

set_option autoImplicit false
namespace Crypto.Kzg.Fft.X86_64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open X86
open Crypto.X86_64 (byteView Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (step_add_operand DataGrants)
open Crypto.X86_64 (DataByte)
set_option linter.unusedSimpArgs false

variable {c : Context} {s : Cpu} {d m j : Nat} {z : Cursor}

theorem begin_stage (h : Running c s)
    (pc : s.rip = c.base + 38#64) :
    At c (Edge.start.result s) (.phase (.guard 0 (c.req.n / 2))) ∧
    Outside c.frame.area (view s) (view (Edge.start.result s)) := by
  have raw := start_effect s h.live
  obtain ⟨u,mem⟩ := move (e := .start) h pc raw
  have fit := RequestFit c h.active.ready.layout
  refine ⟨⟨u.running,?_,show StageRegs _ _ _ from ⟨u.depth,?_,by omega⟩⟩,u.outside⟩
  · rw [u.pc,pc,BitVec.add_assoc];apply congrArg (c.base + ·);simp only [offset];decide +kernel
  · rw [u.stride,h.regs.size,div_word fit]
    rfl

theorem advance (h : At c s (.phase (.nextStage d m))) :
    At c (Edge.stageNext.result s) (.phase (.guard (d+1) (m/2))) ∧
    Outside c.frame.area (view s) (view (Edge.stageNext.result s)) := by
  have raw := stageNext_effect s h.running.live (by
    rw [h.pc,offset,BitVec.add_assoc]
    rw [show BitVec.ofNat 64 286 + (-239#64) = BitVec.ofNat 64 47 by decide +kernel]
    exact h.running.canonical_at 47 (by decide))
  obtain ⟨u,mem⟩ := move (e := .stageNext) h.running h.pc raw
  have g : StageRegs s d m := h.data
  refine ⟨⟨u.running,?_,show StageRegs _ _ _ from ⟨?_,?_,by have := g.fits;omega⟩⟩,u.outside⟩
  · rw [u.pc,h.pc,BitVec.add_assoc];apply congrArg (c.base + ·);simp only [offset];decide +kernel
  · rw [u.depth,g.depth,inc_word]
  · rw [u.stride,g.stride,div_word g.fits]
    rfl

theorem finish (h : At c s (.phase (.guard c.req.k 0))) :
    At c (Edge.stageGuard.result s) (.phase .mode) ∧
    Outside c.frame.area (view s) (view (Edge.stageGuard.result s)) := by
  have raw := stageGuard_effect s h.running.live (by
    rw [h.pc,BitVec.add_assoc]
    exact h.running.canonical_at 298 (by decide))
  obtain ⟨u,mem⟩ := move (e := .stageGuard) h.running h.pc raw
  have g : StageRegs s c.req.k 0 := h.data
  refine ⟨⟨u.running,?_,u.depth.trans g.depth⟩,u.outside⟩
  rw [u.pc,h.pc,g.stride,if_pos rfl,BitVec.add_assoc];apply congrArg (c.base + ·);simp only [offset];decide +kernel

theorem forward (h : At c s (.phase .mode)) (forward : c.req.inverse = false) :
    At c (Edge.inverseGuard.result s) (.phase .done) ∧
    Outside c.frame.area (view s) (view (Edge.inverseGuard.result s)) := by
  have raw := inverseGuard_effect s h.running.live (by
    rw [h.pc,BitVec.add_assoc]
    exact h.running.canonical_at 442 (by decide))
  obtain ⟨u,mem⟩ := move (e := .inverseGuard) h.running h.pc raw
  refine ⟨⟨u.running,?_,True.intro⟩,u.outside⟩
  rw [u.pc,h.pc,h.running.regs.flag,forward,if_neg (by decide : ¬false = true),if_pos rfl,BitVec.add_assoc];apply congrArg (c.base + ·);simp only [offset];decide +kernel

theorem scale_start (h : At c s .initialize) (a : Factor c s) :
    At c (Edge.scaleStart.result s) (.phase (.normalize 0)) ∧
    Outside c.frame.area (view s) (view (Edge.scaleStart.result s)) := by
  have raw := scaleStart_effect s h.running.live
  obtain ⟨u,mem⟩ := move (e := .scaleStart) h.running h.pc raw
  have kept : Factor c (Edge.scaleStart.result s) := by
    unfold Factor view
    rw [mem]
    exact a
  refine ⟨⟨u.running,?_,And.intro u.depth kept⟩,u.outside⟩
  rw [u.pc,h.pc,BitVec.add_assoc];apply congrArg (c.base + ·);simp only [offset];decide +kernel

theorem scale_next (h : At c s (.scaleLatch j)) (hj : j < c.req.n) (a : Factor c s) :
    At c (Edge.scaleNext.result s) (.phase (nextScale c.req.k j)) ∧
    view s = view (Edge.scaleNext.result s) := by
  have raw := scaleNext_effect s h.running.live (by
    rw [h.pc,offset,BitVec.add_assoc]
    rw [show BitVec.ofNat 64 433 + (-68#64) = BitVec.ofNat 64 365 by decide +kernel]
    exact h.running.canonical_at 365 (by decide))
  obtain ⟨u,mem⟩ := move (e := .scaleNext) h.running h.pc raw
  have g : s.regs.get .r14 = BitVec.ofNat 64 j := h.data
  have fit := RequestFit c h.running.active.ready.layout
  have kept : Factor c (Edge.scaleNext.result s) := by
    unfold Factor view
    rw [mem]
    exact a
  refine ⟨⟨u.running,?_,?_⟩,by unfold view;rw [mem]⟩
  · rw [u.pc,h.pc,g,h.running.regs.size,if_congr (next_test fit hj) rfl rfl]
    change _ = c.base + BitVec.ofNat 64 (offset (.phase (if j+1 < c.req.n then .normalize (j+1) else .done)))
    split <;> rw [BitVec.add_assoc] <;> apply congrArg (c.base + ·) <;> simp only [offset] <;> decide +kernel
  · unfold nextScale
    split
    · exact And.intro (u.depth.trans (by rw [g,inc_word])) kept
    · exact True.intro

theorem pair_next (h : At c s (.latch z)) (hj : z.j < c.req.n / 2) :
    At c (Edge.pairNext.result s) (.phase (nextPair c.req.k z.d z.m z.j)) ∧
    Outside c.frame.area (view s) (view (Edge.pairNext.result s)) := by
  have raw := pairNext_effect s h.running.live (by
    rw [h.pc,offset,BitVec.add_assoc]
    rw [show BitVec.ofNat 64 257 + (-192#64) = BitVec.ofNat 64 65 by decide +kernel]
    exact h.running.canonical_at 65 (by decide))
  have u := tick (e := .pairNext) h.running h.pc raw
  have g : PairRegs s z.d z.m z.j := h.data
  have fit := RequestFit c h.running.active.ready.layout
  have idx : index s = BitVec.ofNat 64 z.j := g.index
  have step : StageRegs (Edge.pairNext.result s) z.d z.m :=
    ⟨u.depth.trans g.depth,u.stride.trans g.stride,g.fits⟩
  refine ⟨⟨u.running,?_,?_⟩,u.outside⟩
  · rw [u.pc,h.pc,idx,h.running.regs.size,div_word fit,pow_one]
    rw [if_congr (next_test (by omega : c.req.n/2 < 2^64) hj) rfl rfl]
    change _ = c.base + BitVec.ofNat 64 (offset (.phase (if z.j+1 < c.req.n/2 then
      .butterfly z.d z.m (z.j+1) else .nextStage z.d z.m)))
    split <;> rw [BitVec.add_assoc] <;> apply congrArg (c.base + ·) <;> simp only [offset] <;> decide +kernel
  · unfold nextPair
    split
    · exact (show PairRegs _ _ _ _ from ⟨step,u.index.trans (by rw [idx,inc_word])⟩)
    · exact step

structure Started (c : Context) (s : Cpu) (d m : Nat) : Prop where
  running : Running c s
  pc : s.rip = c.base + 56#64
  stage : StageRegs s d m

theorem start_stage (h : At c s (.phase (.guard d m))) (positive : 0 < m) :
    Started c (Edge.stageGuard.result s) d m ∧
    Outside c.frame.area (view s) (view (Edge.stageGuard.result s)) := by
  have raw := stageGuard_effect s h.running.live (by
    rw [h.pc,BitVec.add_assoc]
    exact h.running.canonical_at 298 (by decide))
  obtain ⟨u,mem⟩ := move (e := .stageGuard) h.running h.pc raw
  have g : StageRegs s d m := h.data
  refine ⟨⟨u.running,?_,⟨u.depth.trans g.depth,u.stride.trans g.stride,g.fits⟩⟩,u.outside⟩
  rw [u.pc,h.pc,g.stride,if_neg (test_zero positive g.fits),BitVec.add_assoc];apply congrArg (c.base + ·);simp only [offset];decide +kernel

theorem reset_pair (h : Started c s d m) :
    At c (Edge.reset.result s) (.phase (.butterfly d m 0)) ∧
    Outside c.frame.area (view s) (view (Edge.reset.result s)) := by
  have raw := reset_effect s h.running.live
  have u := tick (e := .reset) h.running h.pc raw
  have g := h.stage
  have q : PairRegs (Edge.reset.result s) d m 0 :=
    ⟨⟨u.depth.trans g.depth,u.stride.trans g.stride,g.fits⟩,u.index⟩
  refine ⟨⟨u.running,?_,q⟩,u.outside⟩
  rw [u.pc,h.pc,BitVec.add_assoc];apply congrArg (c.base + ·);simp only [offset];decide +kernel

end Crypto.Kzg.Fft.X86_64
