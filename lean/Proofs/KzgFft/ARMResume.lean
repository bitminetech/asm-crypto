import Proofs.KzgFft.ARMAdmission

set_option autoImplicit false
namespace Crypto.Kzg.Fft.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack write_of_perm exec_of_perm Outside)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

open Crypto.Kzg.BatchInverse (disjoint_part)

open EthLib.Cryptography.Bls (Fr)
open Crypto.Kzg.BatchInverse (FieldCall residue)

open Crypto.Kzg.BatchInverse (slot scalar_same)

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
set_option linter.unusedSimpArgs false


set_option maxHeartbeats 3200000
variable {c : Context} {s t : State}

open Crypto.Kzg.FrInverse (encodeValue)
open Crypto.Kzg.BatchInverse (Stored stored_limbs)

open Crypto.KzgBitReversal (arena)
open Crypto.KzgBitReversal.ARM64 (Invocation codeRegion inputRegion)

open Crypto.KzgBitReversal.ARM64 (NativeResult)
variable {es : List (InstructionObservation)}

structure StageEntry (c : Context) (s : State) : Prop where
  running : Running c s
  pc : s.pc = c.base + 56#64
  data : Represents (cells c.req.state (view s))
    (permute (values c.req.state (view c.entry) (2^c.req.k)))

theorem Dispatched.resume (a : Dispatched c s) (r : ReversalImage c) (path : c.Path s es t)
    (ans : NativeResult (a.invocation r) t) : StageEntry c t := by
  have l := a.active.ready.layout
  have eq := ans.entriesEq
  change Crypto.KzgBitReversal.entries (bits := c.req.k) (stride := 32)
    (s.readReg64 .x0) (view t).read8 = Crypto.KzgBitReversal.reference
      (Crypto.KzgBitReversal.entries (s.readReg64 .x0) (view s).read8) at eq
  rw [a.state] at eq
  have rev : Reversed c.req.state (view s) (view t) c.req.k := eq
  have data := rev.rep (l.before a.away a.opened.inputs)
  have keep : Preserved c.req c.frame (view s) (view t) := by
    apply Preserved.external (a := c.req.state) l _ (fun _ hp => hp)
    intro p hf hx
    rw [← a.arena_eq] at hx
    exact ans.outside p hx
  have active := a.active.step path keep
  refine ⟨⟨active,⟨ans.stack.trans a.stack,?_,?_,?_,?_⟩,ans.live⟩,ans.returns.trans a.ret,data⟩
  · exact (ans.abi.regs 19#5 (by decide +kernel)).trans a.vals
  · exact (ans.abi.regs 20#5 (by decide +kernel)).trans a.size
  · exact (ans.abi.regs 21#5 (by decide +kernel)).trans a.roots
  · exact (ans.abi.regs 22#5 (by decide +kernel)).trans a.flag

theorem prefix_public {d : Context} (same : Public c d) (h : Ready c c.entry) (k : Ready d d.entry)
    (lc : Live c.entry) (ld : Live d.entry) (a : Opened c) (b : Opened d) :
    prefixEvents c = prefixEvents d ∧ (prefixEvents c).length ≤ 25 := by
  obtain ⟨eq,cost⟩ := entry_public same h k lc ld
  have pc : (captured c).pc = (captured d).pc := by rw [a.init.pc,b.init.pc,same.base]
  have sp : (captured c).sp = (captured d).sp := by rw [a.init.stack,b.init.stack,same.stack]
  rw [prefixEvents,prefixEvents,List.length_append]
  constructor
  · rw [eq]
    simp (config := {decide := true}) [reverseEvents,instructionObservation,callAt,dataAccesses,execInstWithSvc,
      State.advancePC,State.setPC,State.writeReg64,pc,sp]
  · exact Nat.add_le_add_right cost 1

#print axioms Dispatched.resume
#print axioms prefix_public
end Crypto.Kzg.Fft.ARM64
