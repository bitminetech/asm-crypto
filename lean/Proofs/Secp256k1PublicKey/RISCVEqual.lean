import Proofs.Secp256k1PublicKey.GeneratorBridge
import Proofs.Secp256k1PublicKey.RISCVAcceptPair
import Proofs.Secp256k1PublicKey.RISCVPlatform
import Proofs.Secp256k1PublicKey.RISCVRejectedSail

namespace Crypto.Secp256k1.PublicKey.RISCV64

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

set_option maxRecDepth 26000
set_option maxHeartbeats 4400000

structure ContractEnvironment {base : Addr} (c : SailCall base) extends SailEnvironment c where
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scope base c.cpu) (event tick state)

def nativeResult (s : CPU) : Option (Vector UInt8 33) := reference (digestAt s.mem (s.reg 10#5))

private theorem reference_valid {s : CPU} (yes : valid (inputValue s) = true) :
    nativeResult s = some (encode (acceptedPair s)) := by
  unfold nativeResult reference derive
  unfold inputValue Crypto.Kzg.FrFromDigest.digestValue at yes
  rw [yes]
  rfl

private theorem reference_invalid {s : CPU} (bad : valid (inputValue s) = false) :
    nativeResult s = none := by
  unfold nativeResult reference derive
  unfold inputValue Crypto.Kzg.FrFromDigest.digestValue at bad
  rw [bad]
  rfl

def OutputMatches (s t : CPU) : Prop :=
  match nativeResult s with
  | none => ∀ p, (output s).Contains p → t.mem.cells p = s.mem.cells p
  | some bytes => ∀ i : Fin 33, t.mem.read8 (s.reg 11#5 + BitVec.ofNat 64 i.val) = (bytes.get i).toBitVec

structure Result {base : Addr} (c : SailCall base) (out : CPU) : Prop where
  status : out.reg 10#5 = if (nativeResult c.cpu).isSome then 0#64 else 4#64
  output : OutputMatches c.cpu out
  stack : out.reg 2#5 = c.cpu.reg 2#5
  pc : out.pc = c.cpu.reg 1#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  gp : out.reg 3#5 = c.cpu.reg 3#5
  tp : out.reg 4#5 = c.cpu.reg 4#5
  outside : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p
  upstream : OutputMatches c.cpu out → ethlibOutput (inputValue c.cpu)
    (fun i => out.mem.read8 (c.cpu.reg 11#5 + BitVec.ofNat 64 i.val))
    (∀ p, (Crypto.Secp256k1.PublicKey.RISCV64.output c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p)

def SailExecution {base : Addr} {c : SailCall base} (env : ContractEnvironment c)
    (events : List (List Access)) (out : CPU) : Prop :=
  ∃ machine, Crypto.RISCV64.SailPort.OpSchedule Crypto.X25519.Invert.RISCV64.instruction
    Crypto.X25519.Invert.RISCV64.Op.width Crypto.X25519.Invert.RISCV64.Op.step
    Crypto.X25519.Invert.RISCV64.Op.accesses env.schedule 0 env.machine c.cpu events machine out ∧
    StateAgrees machine out ∧ SystemRegistersAgree env.machine machine

private theorem realize {base : Addr} (c : SailCall base) (env : ContractEnvironment c)
    {body : CPU} {events : List (List Access)} (path : Replay (imagesAt base) c.cpu events body) :
    ∃ actual, SailExecution env events actual ∧ BorrowAgreement (scope base c.cpu).protected body actual ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base c.cpu) (memoryEvent a) := by
  have borrowed := path.borrowed_accesses c.permissions
  have held (r : Image) (j : Nat) (fit : j < byteLength ((imagesAt base).bytes r) + 2) :
      (scope base c.cpu).protected ((imagesAt base).address r + BitVec.ofNat 64 j) :=
    .inl (.inr (.inr ⟨r, caller_region_contains_offset (codeRegion base r) (c.invocation.codeExtent r) j fit⟩))
  obtain ⟨actual, scheduled, agreement⟩ := path.scheduled env.schedule 0
    (BorrowAgreement.refl _ _) (fun e he a ha => within_scope (borrowed e he a ha))
    (fun r j fit => held r j (by omega))
  obtain ⟨machine, ran, agrees, system⟩ := scheduled_transfer_preserves_system scheduled c.invocation.loaded
    c.placement held env.ram borrowed env.board env.initial
  exact ⟨actual, ⟨machine, ran, agrees, system⟩, agreement, borrowed⟩

private theorem Result.accept {base : Addr} {c : SailCall base} {serial actual : CPU}
    {events : List (List Access)} (path : Replay (imagesAt base) c.cpu events serial)
    (ready : Accepted c.cpu serial (acceptedPair c.cpu)) (yes : valid (inputValue c.cpu) = true)
    (agreement : BorrowAgreement (scope base c.cpu).protected serial actual) : Result c actual := by
  have reg (r : BitVec 5) : actual.reg r = serial.reg r := by simp only [CPU.reg, agreement.registers]
  have same := reference_valid yes
  have gp := keeps_platform path c.invocation.loaded 3#5 (Or.inl rfl)
  have tp := keeps_platform path c.invocation.loaded 4#5 (Or.inr rfl)
  refine ⟨?_, ?_, (reg _).trans ready.stack, agreement.pc.symm.trans ready.pc,
    fun i => (reg _).trans (ready.savedRegs i), (reg _).trans gp, (reg _).trans tp, ?_, fun h => ethlibOutput_of_local _ _ _ h⟩
  · rw [same]
    exact (reg _).trans ready.status
  · unfold OutputMatches
    rw [same]
    intro i
    let p := c.cpu.reg 11#5 + BitVec.ofNat 64 i.val
    have inside : (Crypto.Secp256k1.PublicKey.RISCV64.output c.cpu).Contains p := caller_region_contains_offset _ c.invocation.outputWrite.valid i.val i.isLt
    exact (read8_of_cell p (agreement.memory p (.inr (.inr inside))).symm).trans (ready.bytes i)
  · intro q inside beyond
    exact (agreement.memory q inside).symm.trans
      (ready.outside q (fun hit => beyond (.inl hit)) (fun hit => beyond (.inr hit)))

private theorem Result.reject {base : Addr} {c : SailCall base} {serial actual : CPU}
    {events : List (List Access)} (path : Replay (imagesAt base) c.cpu events serial)
    (ready : Rejected c.cpu serial) (bad : valid (inputValue c.cpu) = false)
    (agreement : BorrowAgreement (scope base c.cpu).protected serial actual) : Result c actual := by
  have reg (r : BitVec 5) : actual.reg r = serial.reg r := by simp only [CPU.reg, agreement.registers]
  have same := reference_invalid bad
  have gp := keeps_platform path c.invocation.loaded 3#5 (Or.inl rfl)
  have tp := keeps_platform path c.invocation.loaded 4#5 (Or.inr rfl)
  refine ⟨?_, ?_, (reg _).trans ready.stack, agreement.pc.symm.trans ready.pc,
    fun i => (reg _).trans (ready.savedRegs i), (reg _).trans gp, (reg _).trans tp, ?_, fun h => ethlibOutput_of_local _ _ _ h⟩
  · rw [same]
    exact (reg _).trans ready.status
  · unfold OutputMatches
    rw [same]
    intro p inside
    exact (agreement.memory p (.inr (.inr inside))).symm.trans
      (ready.outside p (fun hit => c.invocation.frameOutput p ⟨hit, inside⟩))
  · intro p held beyond
    exact (agreement.memory p held).symm.trans (ready.outside p (fun hit => beyond (.inl hit)))

private theorem rejected_bound (s : CPU) : (rejectedEvents s).length ≤ acceptedBound := by
  simp only [rejectedEvents, List.length_append, observations_length]
  exact Nat.le_trans (by decide +kernel : entryCode.length + gate.length + restoreCode.length ≤ 325)
    (by unfold acceptedBound; omega)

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
  samePublic := fun a b => SamePublic a.cpu b.cpu

namespace secp256k1_public_key

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    cases validKey : valid (inputValue c.cpu) with
    | false =>
      obtain ⟨native, output⟩ := rejected_replay c.invocation validKey
      obtain ⟨out, run, agreement, rights⟩ := realize c env native
      refine ⟨out, rejectedEvents c.cpu, run, rejected_bound c.cpu, Result.reject native output validKey agreement, ?_⟩
      intro event seen access observed
      obtain ⟨op, found, rfl⟩ := List.mem_map.mp observed
      exact rights event seen op found
    | true =>
      obtain ⟨_, events, native, output, bound⟩ :=
        accepted_replay c.invocation validKey (fun r => (c.placement (.affine (.leaf r))).executable)
      obtain ⟨out, run, agreement, rights⟩ := realize c env native
      refine ⟨out, events, run, bound, Result.accept native output validKey agreement, ?_⟩
      intro event seen access observed
      obtain ⟨op, found, rfl⟩ := List.mem_map.mp observed
      exact rights event seen op found
  · intro base c d envC envD same _
    cases validKey : valid (inputValue c.cpu) with
    | false =>
      have bad := same.acceptance.symm.trans validKey
      obtain ⟨a, _⟩ := rejected_replay c.invocation validKey
      obtain ⟨b, _⟩ := rejected_replay d.invocation bad
      have traces := rejection_public c.invocation d.invocation same validKey
      obtain ⟨actC, runC, _, _⟩ := realize c envC a
      have sameB : Replay (imagesAt base) d.cpu (rejectedEvents c.cpu) (rejected d.cpu) := traces.symm ▸ b
      obtain ⟨actD, runD, _, _⟩ := realize d envD sameB
      exact ⟨actC, actD, rejectedEvents c.cpu, (rejectedEvents c.cpu).length, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
    | true =>
      obtain ⟨_, _, events, a, b, _, _⟩ := accepted_pair c.invocation d.invocation same validKey
        (fun r => (c.placement (.affine (.leaf r))).executable)
        (fun r => (d.placement (.affine (.leaf r))).executable)
      obtain ⟨actC, runC, _, _⟩ := realize c envC a
      obtain ⟨actD, runD, _, _⟩ := realize d envD b
      exact ⟨actC, actD, events, events.length, ⟨runC, rfl⟩, ⟨runD, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

#print axioms equal

end secp256k1_public_key
end Crypto.Secp256k1.PublicKey.RISCV64
