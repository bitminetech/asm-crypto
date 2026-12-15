import Proofs.BlsG1AddSelect.ARMEntry
import Proofs.BlsG1Add.ARMStandardPlatform

open Crypto.ChaCha20.ARM64 (execute)

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6600000

namespace Crypto.BlsG1AddSelect.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Add (project polynomial)
open Crypto.BlsG1Add.ARM64 (PredicateFacts SelectorPrepared SelectorValues boolWord destination
  doubleCandidate generalCandidate infinityCandidate originalFirst originalSecond poolEntry poolPtr
  predicate_facts predicates readInfluence readyLoop selectLoop selectorEntryCode)
open Crypto.BlsG1Add.Standard.ARM64 hiding Invocation scopeAt
open Crypto.BlsG1Double (pointRegion pointValue coordinates decode readPoint)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFp12Conjugate (slice slice_valid slices_disjoint)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

attribute [local irreducible] predicates poolEntry readyLoop selectLoop selectorOutput

def bodyFirstPoint (s : State) := readPoint s.mem (bodyLayout s).first
def bodySecondPoint (s : State) := readPoint s.mem (bodyLayout s).second

private theorem selector_values {base : Word} (c : BodyInvocation base)
    (a : SelectorPrepared c.cpu (predicates c.cpu) (readyLoop c.cpu))
    (f : PredicateFacts c.cpu (predicates c.cpu)) :
    SelectorValues (readyLoop c.cpu) (bodyFirstPoint c.cpu) (bodySecondPoint c.cpu) := by
  let s := c.cpu
  let l := bodyLayout s
  let after := readyLoop s
  have first := point_coordinates c.workspace false
  have second := point_coordinates c.workspace true
  have preservedInput (side : Bool) :
      pointValue after.mem (l.input side) = pointValue s.mem (l.input side) := by
    apply point_agrees _ _ _ (c.resources.inputs side)
    intro p hit
    apply a.frame
    exact fun changed => c.resources.workInput side p ⟨infinity_inside c.resources p changed,hit⟩
  have preservedWork (off : Nat) (low : 144 ≤ off) (high : off+144 ≤ 720) :
      pointValue after.mem (l.work+BitVec.ofNat 64 off) = pointValue s.mem (l.work+BitVec.ofNat 64 off) := by
    apply point_agrees _ _ _ (copy_point_valid c.resources off high)
    intro p hit
    apply a.frame
    intro changed
    have inside : (slice l.workspace 0 144).Contains p := by
      simpa [Layout.workspace,pointRegion,slice] using changed
    exact slices_disjoint l.workspace 0 144 off 144 c.resources.workspace low high (by decide) (by decide)
      p ⟨inside,hit⟩
  have mask4 := a.masks 4#5 (by decide) (by decide)
  have mask5 := a.masks 5#5 (by decide) (by decide)
  have mask6 := a.masks 6#5 (by decide) (by decide)
  have mask7 := a.masks 7#5 (by decide) (by decide)
  refine ⟨?_,?_,?_,?_,a.constant,?_,?_,?_,?_⟩
  · change pointValue after.mem (originalFirst after) = _
    rw [a.first]
    exact (preservedInput false).trans first
  · change pointValue after.mem (originalSecond after) = _
    rw [a.second]
    exact (preservedInput true).trans second
  · change pointValue after.mem (generalCandidate after) = _
    rw [a.generic]
    exact (preservedWork 576 (by decide) (by decide)).trans c.workspace.generic
  · change pointValue after.mem (doubleCandidate after) = _
    rw [a.doubled]
    exact (preservedWork 288 (by decide) (by decide)).trans c.workspace.doubled
  · rw [mask7,f.firstInfinity]
    exact congrArg boolWord (congrArg (· == 0) (congrArg (fun x : Nat × Nat × Nat => x.2.2) first))
  · rw [mask6,f.secondInfinity]
    exact congrArg boolWord (congrArg (· == 0) (congrArg (fun x : Nat × Nat × Nat => x.2.2) second))
  · have l₁ : readInfluence s (s.readReg64 .x3+96#64) = _ := c.workspace.u1
    have l₂ : readInfluence s (s.readReg64 .x3+144#64) = _ := c.workspace.u2
    rw [mask5,f.sameU,l₁,l₂]; rfl
  · have l₁ : readInfluence s (s.readReg64 .x3+192#64) = _ := c.workspace.s1
    have l₂ : readInfluence s (s.readReg64 .x3+240#64) = _ := c.workspace.s2
    rw [mask4,f.sameS,l₁,l₂]; rfl

structure BodyResult (s out : State) : Prop where
  value : pointValue out.mem (bodyLayout s).out = (reference (bodyFirstPoint s) (bodySecondPoint s)).1
  infinity : pointValue out.mem (bodyLayout s).work = (reference (bodyFirstPoint s) (bodySecondPoint s)).2
  sp : out.sp = s.sp
  ret : out.pc = s.readReg64 .lr
  status : out.readReg64 .x0 = 0#64
  live : out.status = .Running
  regs : ∀ r : BitVec 5, 18 ≤ r.toNat → out.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  frame : ∀ p, ¬(pointRegion (bodyLayout s).out).Contains p → ¬(bodyLayout s).infinity.Contains p →
    out.mem.cells p = s.mem.cells p

theorem body_serial {base : Word} (c : BodyInvocation base) :
    ∃ out events, FamilyPath base c.cpu events out ∧ SelectorTranscript base c.cpu events ∧ BodyResult c.cpu out := by
  have rights := predicates_allowed c
  have flags := predicate_facts c.cpu rights
  have fill := fill_allowed c flags
  have place := pool_located c flags
  have one : (Crypto.BlsFpNeg.ARM64.readWords (poolEntry c.cpu).mem (poolPtr (poolEntry c.cpu))).value =
      2^384 % Crypto.BlsFpNeg.modulus := by rw [place.1,place.2.2]; exact c.one
  obtain ⟨setup,pre,prep,a⟩ := run_preparation rights fill one c.pc c.live c.code
  have start := loop_allowed c pre a
  have pc : (readyLoop c.cpu).pc = selectorBase base+384#64 := by rw [a.pc,c.pc,BitVec.add_assoc]; rfl
  obtain ⟨loop,tail,body,exactLoop,exactTail,b⟩ := emit_selector start (pre.keeps_code c.code)
    (a.live.trans c.live) pc a.counter
  let out := selectorOutput (readyLoop c.cpu)
  have candidate := emitted_value b (bodyFirstPoint c.cpu) (bodySecondPoint c.cpu) (selector_values c a flags)
  have destinationEq : destination (readyLoop c.cpu) = (bodyLayout c.cpu).out := a.dst
  have infinityEq : infinityCandidate (readyLoop c.cpu) = (bodyLayout c.cpu).work := a.infinity
  rw [destinationEq] at candidate
  have scratch : pointValue out.mem (bodyLayout c.cpu).work = (reference (bodyFirstPoint c.cpu) (bodySecondPoint c.cpu)).2 := by
    have preserve := point_agrees out.mem (readyLoop c.cpu).mem _ (infinity_valid c.resources)
      (fun p hit => b.frame p (fun wrote =>
        c.resources.out_infinity p ⟨destinationEq ▸ wrote,hit⟩))
    change _ = Crypto.BlsG1Double.coordinates (EthLib.Cryptography.Bls.G1.zero : EthLib.Cryptography.Bls.G1 EthLib.Cryptography.Bls.Fp)
    rw [preserve,← infinityEq]
    exact a.constant
  have abi := selector_body_frame c.cpu rights
  refine ⟨out,setup ++ (loop ++ tail),pre.append body,⟨rights,fill,a,start,setup,loop,tail,prep,exactLoop,exactTail,rfl⟩,
    ⟨candidate,scratch,b.sp.trans a.sp,b.ret.trans a.lr,b.status,b.live,(fun r saved => abi.regs r (decide_eq_true saved)),?_⟩⟩
  intro p outsideOut outsideScratch
  exact (b.frame p (destinationEq.symm ▸ outsideOut)).trans (a.frame p outsideScratch)

def firstPoint (s : State) := readPoint s.mem (layout s).first
def secondPoint (s : State) := readPoint s.mem (layout s).second

structure SerialResult (s out : State) : Prop where
  value : pointValue out.mem (layout s).out = (reference (firstPoint s) (secondPoint s)).1
  infinity : pointValue out.mem (layout s).work = (reference (firstPoint s) (secondPoint s)).2
  sp : out.sp = s.sp
  ret : out.pc = s.readReg64 .lr
  status : out.readReg64 .x0 = 0#64
  live : out.status = .Running
  regs : ∀ r : BitVec 5, 18 ≤ r.toNat → out.readReg64 (.gpr r) = s.readReg64 (.gpr r)
  frame : ∀ p, ¬(pointRegion (layout s).out).Contains p → ¬(layout s).infinity.Contains p →
    out.mem.cells p = s.mem.cells p

structure Transcript (base : Word) (s : State) (events : List InstructionObservation) : Prop where
  body : ∃ later, SelectorTranscript base (selectorBody s) later ∧
    events = Crypto.HMACSHA256.ARM64.decodedEvents selectorEntryCode s ++ later

theorem serial {base : Word} (c : Invocation base) :
    ∃ out events, FamilyPath base c.cpu events out ∧ Transcript base c.cpu events ∧ SerialResult c.cpu out := by
  obtain ⟨out,later,path,replay,body⟩ := body_serial c.body
  change FamilyPath base (selectorBody c.cpu) later out at path
  change SelectorTranscript base (selectorBody c.cpu) later at replay
  change BodyResult (selectorBody c.cpu) out at body
  have entered := selector_entry_path c.pc c.live c.code
  have f := selector_entry c.cpu
  have first : bodyFirstPoint (selectorBody c.cpu) = firstPoint c.cpu := by
    unfold bodyFirstPoint firstPoint
    rw [body_layout,f.memory]
  have second : bodySecondPoint (selectorBody c.cpu) = secondPoint c.cpu := by
    unfold bodySecondPoint secondPoint
    rw [body_layout,f.memory]
  have value := body.value
  have infinity := body.infinity
  rw [body_layout,first,second] at value infinity
  refine ⟨out,_,entered.append path,⟨later,replay,rfl⟩,
    ⟨value,infinity,body.sp.trans f.sp,body.ret.trans f.link,body.status,body.live,?_,?_⟩⟩
  · intro r hr
    exact (body.regs r hr).trans ((selector_entry_frame _).regs r (decide_eq_true hr))
  · intro p outsideOut outsideScratch
    have frame := body.frame p
    rw [body_layout,f.memory] at frame
    exact frame outsideOut outsideScratch

end Crypto.BlsG1AddSelect.ARM64
