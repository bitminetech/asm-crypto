import Proofs.KzgFk20.ARMEntryTrace
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false
namespace Crypto.Kzg.Fk20.ARM64
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Stack)

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded InstructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents_append savedRegister)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset)

structure Origin where
  world : Session
  side : Bool
  entry : State
  initial : world.Initial side entry

abbrev Origin.base (c : Origin) := c.world.base
abbrev Origin.req (c : Origin) := c.world.req
abbrev Origin.frame (c : Origin) := layoutAt c.entry
abbrev Origin.Path (c : Origin) := c.world.Parent c.side
def Live (s : State) := s.status = .Running

variable {c d : Origin} {s t : State}

theorem Origin.frame_eq (c : Origin) : c.frame = c.world.frame := c.initial.frame.symm
theorem Origin.layout (c : Origin) : Layout c.req c.frame := c.initial.layout



open EthLib.Cryptography.Kzg (TrustedSetup)
variable {st st' : TrustedSetup}
open Crypto.Kzg.G1Lincomb.ARM64 (RestoredFrame leaveFrame)
structure Answer (c : Origin) (st : TrustedSetup) (s : State) : Prop where
  ready : c.world.Ready c.side s
  live : Live s
  stack : s.sp = c.frame.low
  pc : s.pc = c.base + 372#64
  saved : Saved c.entry s
  output : c.req.Result st (view c.entry) (view s)
structure Link (c : Origin) : Prop where
  aligned : c.entry.spAligned = true

theorem Answer.returned (a : Answer c st s) (k : Link c) : RestoredFrame c.entry s := by
  have h := a.ready
  apply exit_effect a.saved c.layout.good a.stack k.aligned a.live
  intro j
  have r := caller_region_read _ _ (save_valid c.layout.good)
    (fun p hit => h.read p (.inl (.inr (c.initial.saveArea p hit)))) (8*j.val) 8 (by change 8*j.val+8 ≤ 96;omega)
  rw [c.layout.good.saved_eq] at r
  exact r

theorem exit_eq (s : State) : exitState s = G1Lincomb.ARM64.returned s := by rw [exitState,same_leave];rfl

theorem Answer.exit_path (a : Answer c st s) (k : Link c) :
    c.Path s (decodedEvents leave s) (exitState s) := by
  refine segment fragments.leaveOK a.pc a.ready.code ?_
  change (exitState s).status = .Running
  rw [exit_eq]
  exact (a.returned k).live

theorem exit_public (base : c.base = d.base) (stack : c.frame = d.frame) (a : Answer c st s) (b : Answer d st' t) (l : Link c) (r : Link d)
    (link : c.entry.readReg64 .lr = d.entry.readReg64 .lr) :
    decodedEvents leave s = decodedEvents leave t ∧ (decodedEvents leave s).length ≤ 16 := by
  have pc : s.pc = t.pc := by rw [a.pc,b.pc,base]
  have sp : s.sp = t.sp := by exact a.stack.trans ((congrArg Stack.low stack).trans b.stack.symm)
  constructor
  · rw [same_leave]
    change decodedEvents leaveFrame s = decodedEvents leaveFrame t
    rw [(a.returned l).events,(b.returned r).events,pc,sp,link]
  · rw [Crypto.HMACSHA256.ARM64.decodedEvents_length];decide +kernel

structure Result (c : Origin) (st : TrustedSetup) (t : State) : Prop where
  output : c.req.Result st (view c.entry) (view t)
  pc : t.pc = c.entry.readReg64 .lr
  stack : t.sp = c.entry.sp
  live : t.status = .Running
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) = c.entry.readReg64 (savedRegister i.val)


theorem Answer.memory (a : Answer c st s) (k : Link c) :
    view (exitState s) = view s := by
  have h := a.returned k
  rw [exit_eq]
  exact h.memory

theorem Answer.result (a : Answer c st s) (k : Link c) : Result c st (exitState s) := by
  have h := a.returned k
  rw [exit_eq]
  refine ⟨?_,h.pc,h.stack,h.live,h.saved⟩
  rw [← exit_eq,a.memory k];exact a.output

#print axioms Answer.result

end Crypto.Kzg.Fk20.ARM64
