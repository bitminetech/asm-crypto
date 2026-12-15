import Proofs.Secp256k1ECDH.RISCVPair
import Proofs.Secp256k1ECDH.RISCVAcceptPair
import Proofs.Secp256k1ECDH.RISCVPlatform
import Proofs.Secp256k1ECDH.RISCVSail
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement memoryEvent)
open Crypto.RISCV64.Linked (Replay)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (within_scope frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.Keccak256 (byteLength)
open Crypto.Secp256k1.PointMul.RISCV64 (observations_length restoreCode)
open Crypto.X25519.Invert.RISCV64 (observations)

attribute [local irreducible] LiftX.lift initialKey

set_option maxRecDepth 26000
set_option maxHeartbeats 4400000

open Crypto.RISCV64 (MemorySchedule)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)

structure SailCall (base : Addr) where
  cpu : CPU
  invocation : Initial base cpu
  loader : LiftRequirements base cpu
  permissions : ScopedPermissions (scope base cpu) cpu.mem
  placement : ∀ i : Image, ChunkCodePlacement ((imagesAt base).bytes i) ((imagesAt base).address i) cpu.mem

structure SailEnvironment {base : Addr} (c : SailCall base) where
  schedule : MemorySchedule (scope base c.cpu).protected
  ram : ∀ p, (scope base c.cpu).protected p → RAMWindow p 1
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu

structure ContractEnvironment {base : Addr} (c : SailCall base) extends SailEnvironment c where
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)

def nativeResult (s : CPU) := derive (initialKey s) (inputValue s)

def statusCode : Outcome → Addr
  | .invalidPeer => 5#64
  | .invalidScalar => 4#64
  | .shared _ => 0#64

def OutputMatches (s t : CPU) : Prop :=
  match nativeResult s with
  | .shared bytes => ∀ i : Fin 33, t.mem.read8 (s.reg 12#5 + BitVec.ofNat 64 i.val) = (bytes.get i).toBitVec
  | _ => ∀ p, (output s).Contains p → t.mem.cells p = s.mem.cells p

structure Result {base : Addr} (c : SailCall base) (out : CPU) : Prop where
  status : out.reg 10#5 = statusCode (nativeResult c.cpu)
  output : OutputMatches c.cpu out
  stack : out.reg 2#5 = c.cpu.reg 2#5
  pc : out.pc = c.cpu.reg 1#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  gp : out.reg 3#5 = c.cpu.reg 3#5
  tp : out.reg 4#5 = c.cpu.reg 4#5
  outside : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

def SailExecution {base : Addr} {c : SailCall base} (env : ContractEnvironment c)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, SailRun env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

private theorem realize {base : Addr} (c : SailCall base) (env : ContractEnvironment c)
    {body : CPU} {events : List (List Access)} (path : Replay (imagesAt base) c.cpu events body) :
    ∃ actual, SailExecution env events actual ∧ BorrowAgreement (scope base c.cpu).protected body actual ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  have borrowed := path.borrowed_accesses c.permissions
  have held (r : Image) (j : Nat) (fit : j < byteLength ((imagesAt base).bytes r) + 2) :
      (scope base c.cpu).protected ((imagesAt base).address r + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr (.inr ⟨r, caller_region_contains_offset (codeRegion base r) (c.invocation.codeExtent r) j fit⟩)))
  obtain ⟨actual, scheduled, agreement⟩ := path.scheduled env.schedule 0
    (BorrowAgreement.refl _ _) (fun e he a ha => within_scope (borrowed e he a ha))
    (fun r j fit => held r j (by omega))
  obtain ⟨machine, ran, agrees, system⟩ := scheduled_transfer_preserves_system scheduled c.invocation.loaded
    c.placement held env.ram borrowed env.board env.initial
  exact ⟨actual, ⟨machine, ran, agrees, system⟩, agreement, borrowed⟩

private theorem Result.accept {base : Addr} {c : SailCall base} {serial actual : CPU}
    {events : List (List Access)} (path : Replay (imagesAt base) c.cpu events serial)
    [Prefix c.cpu] (entry : Invocation base c.cpu) (ready : Accepted c.cpu serial (acceptedPair c.cpu)) (yes : valid (inputValue c.cpu) = true)
    (agreement : BorrowAgreement (scope base c.cpu).protected serial actual) : Result c actual := by
  have reg (r : BitVec 5) : actual.reg r = serial.reg r := by simp only [CPU.reg, agreement.registers]
  have same : nativeResult c.cpu = .shared (shared (inputValue c.cpu) (peerPoint c.cpu)) := by
    simp [nativeResult,derive_eq,entry.peer,yes]
  have gp := keeps_platform path c.invocation.loaded 3#5 (Or.inl rfl)
  have tp := keeps_platform path c.invocation.loaded 4#5 (Or.inr rfl)
  refine ⟨?_, ?_, (reg _).trans ready.stack, agreement.pc.symm.trans ready.pc,
    fun i => (reg _).trans (ready.savedRegs i), (reg _).trans gp, (reg _).trans tp, ?_⟩
  · rw [same]
    exact (reg _).trans ready.status
  · unfold OutputMatches
    rw [same]
    intro i
    let p := c.cpu.reg 12#5 + BitVec.ofNat 64 i.val
    have inside : (Crypto.Secp256k1.ECDH.RISCV64.output c.cpu).Contains p := caller_region_contains_offset _ c.invocation.outputWrite.valid i.val i.isLt
    exact (read8_of_cell p (agreement.memory p (.inr (.inr inside))).symm).trans (ready.bytes i)
  · intro q inside beyond
    exact (agreement.memory q inside).symm.trans
      (ready.outside q (fun hit => beyond (.inl hit)) (fun hit => beyond (.inr hit)))

private theorem Result.reject {base : Addr} {c : SailCall base} {serial actual : CPU}
    {events : List (List Access)} (path : Replay (imagesAt base) c.cpu events serial)
    (ready : Rejected c.cpu serial) (same : nativeResult c.cpu = .invalidScalar)
    (agreement : BorrowAgreement (scope base c.cpu).protected serial actual) : Result c actual := by
  have reg (r : BitVec 5) : actual.reg r = serial.reg r := by simp only [CPU.reg, agreement.registers]
  have gp := keeps_platform path c.invocation.loaded 3#5 (Or.inl rfl)
  have tp := keeps_platform path c.invocation.loaded 4#5 (Or.inr rfl)
  refine ⟨?_, ?_, (reg _).trans ready.stack, agreement.pc.symm.trans ready.pc,
    fun i => (reg _).trans (ready.savedRegs i), (reg _).trans gp, (reg _).trans tp, ?_⟩
  · rw [same]
    exact (reg _).trans ready.status
  · unfold OutputMatches
    rw [same]
    intro p inside
    exact (agreement.memory p (.inr (.inr inside))).symm.trans
      (ready.outside p (fun hit => c.invocation.frameOutput p ⟨hit, inside⟩))
  · intro p held beyond
    exact (agreement.memory p held).symm.trans (ready.outside p (fun hit => beyond (.inl hit)))

private theorem Result.badPeer {base : Addr} {c : SailCall base} {serial actual : CPU}
    {events : List (List Access)} (path : Replay (imagesAt base) c.cpu events serial)
    (ready : PeerRejected c.cpu serial) (same : nativeResult c.cpu = .invalidPeer)
    (agreement : BorrowAgreement (scope base c.cpu).protected serial actual) : Result c actual := by
  have reg (r : BitVec 5) : actual.reg r = serial.reg r := by simp only [CPU.reg, agreement.registers]
  have gp := keeps_platform path c.invocation.loaded 3#5 (Or.inl rfl)
  have tp := keeps_platform path c.invocation.loaded 4#5 (Or.inr rfl)
  refine ⟨?_, ?_, (reg _).trans ready.stack, agreement.pc.symm.trans ready.pc,
    fun i => (reg _).trans (ready.savedRegs i), (reg _).trans gp, (reg _).trans tp, ?_⟩
  · rw [same]
    exact (reg _).trans ready.status
  · unfold OutputMatches
    rw [same]
    intro p inside
    exact (agreement.memory p (.inr (.inr inside))).symm.trans
      (ready.outside p (fun hit => c.invocation.frameOutput p ⟨hit, inside⟩))
  · intro p held beyond
    exact (agreement.memory p held).symm.trans (ready.outside p (fun hit => beyond (.inl hit)))

private theorem rejected_bound {base : Addr} {s : CPU} [Prefix s] (c : Invocation base s) :
    (rejectedEvents s).length ≤ acceptedBound := by
  simp only [rejectedEvents,List.length_append,observations_length]
  have h : gate.length + restoreCode.length ≤ 41 := by decide +kernel
  have := c.count
  unfold acceptedBound
  omega

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := SailCall
  Environment := ContractEnvironment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick cpu := env.permitted tick cpu
  result := Result
  stepBound _ := acceptedBound
  scheduled := fun _ env events out => SailExecution env events out
  costed := fun _ env _ events out cost => SailExecution env events out ∧ cost = events.length
  samePublic := fun a b => PublicInputs a.cpu b.cpu

namespace secp256k1_ecdh

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨u,trace,path,ready,count⟩ := validated c.invocation c.loader
    cases peer : basePoint (initialKey c.cpu) with
    | none =>
      obtain ⟨native,output⟩ := peer_rejected c.invocation path ready peer
      have ref : nativeResult c.cpu = .invalidPeer := by rw [nativeResult,derive_eq,peer]
      obtain ⟨out,run,agreement,rights⟩ := realize c env native
      refine ⟨out,_,run,?_,Result.badPeer native output ref agreement,?_⟩
      · change (trace ++ observations restoreCode u).length ≤ acceptedBound
        rw [List.length_append,observations_length]
        have h : restoreCode.length = 15 := by decide +kernel
        unfold acceptedBound
        omega
      · intro event seen access observed
        obtain ⟨op,found,rfl⟩ := List.mem_map.mp observed
        exact rights event seen op found
    | some q =>
      letI : Prefix c.cpu := completePrefix c.cpu u trace q
      have entry : Invocation base c.cpu := peer_accepted c.invocation path ready count peer
      cases validKey : valid (inputValue c.cpu) with
      | false =>
        obtain ⟨native,output⟩ := rejected_replay entry validKey
        have ref : nativeResult c.cpu = .invalidScalar := by simp [nativeResult,derive_eq,peer,validKey]
        obtain ⟨out,run,agreement,rights⟩ := realize c env native
        refine ⟨out,rejectedEvents c.cpu,run,rejected_bound entry,Result.reject native output ref agreement,?_⟩
        intro event seen access observed
        obtain ⟨op,found,rfl⟩ := List.mem_map.mp observed
        exact rights event seen op found
      | true =>
        obtain ⟨_,events,native,output,bound⟩ :=
          accepted_replay entry validKey (fun r => (c.placement (.affine (.leaf r))).executable)
        obtain ⟨out,run,agreement,rights⟩ := realize c env native
        refine ⟨out,events,run,bound,Result.accept native entry output validKey agreement,?_⟩
        intro event seen access observed
        obtain ⟨op,found,rfl⟩ := List.mem_map.mp observed
        exact rights event seen op found
  · intro base c d envC envD same _
    obtain ⟨_,_,events,a,b⟩ := paired c.invocation d.invocation c.loader d.loader same
      (fun r => (c.placement (.affine (.leaf r))).executable)
      (fun r => (d.placement (.affine (.leaf r))).executable)
    obtain ⟨actC,runC,_,_⟩ := realize c envC a
    obtain ⟨actD,runD,_,_⟩ := realize d envD b
    exact ⟨actC,actD,events,events.length,⟨runC,rfl⟩,⟨runD,rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_ecdh
end Crypto.Secp256k1.ECDH.RISCV64
