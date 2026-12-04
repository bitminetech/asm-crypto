import Proofs.ModularAdd.ARMSerial
import Reference.ModularAdd
import Proofs.ARM64.ImportedABI
import Proofs.Poly1305.ARM64Scheduling
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.ModAdd.ARM64

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted)
open Crypto.AES128CTR.ARM64 (PublicRegisters decoded_register_frame nativeSaved)
open EthLib.Base.ByteOrder (ofLE toLE)

def resultRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x0, 32⟩
def leftRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 32⟩
def rightRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x2, 32⟩
def modulusRegion (modulusBytes : Nat) (s : Arm64.State) : Region := ⟨s.readReg64 .x3, modulusBytes⟩
def programRegion (base : Word) : Region := ⟨base, 92⟩

def scopeAt (modulusBytes : Nat) (base : Word) (s : Arm64.State) : BorrowScope where
  shared p := (programRegion base).Contains p ∨
    (leftRegion s).Contains p ∨ (rightRegion s).Contains p ∨ (modulusRegion modulusBytes s).Contains p
  exclusive p := (resultRegion s).Contains p

abbrev encodeLimbs (words : Words) : NumberBytes := toLE 32 words.value

private theorem encoded_value (words : Words) : ofLE (encodeLimbs words) = words.value := by
  rw [EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt words.value_lt

structure Readable (r : Region) (m : Arm64.Memory) : Prop where
  valid : r.Valid
  read : ∀ p, r.Contains p → m.canRead p 1 = true

structure Invocation (modulusBytes : Nat) (base : Word) where
  cpu : Arm64.State
  pc : cpu.pc = base
  live : cpu.status = .Running
  codeLoaded : (program base).CodeLoaded cpu.mem
  codeValid : (programRegion base).Valid
  alignedStack : cpu.spAligned = true
  alignedReturn : (cpu.readReg64 .lr).toNat % 4 = 0
  resultAligned : (cpu.readReg64 .x0).toNat % 8 = 0
  leftAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  rightAligned : (cpu.readReg64 .x2).toNat % 8 = 0
  modulusAligned : (cpu.readReg64 .x3).toNat % 8 = 0
  modulusEnough : 32 ≤ modulusBytes
  left : Readable (leftRegion cpu) cpu.mem
  right : Readable (rightRegion cpu) cpu.mem
  modulus : Readable (modulusRegion modulusBytes cpu) cpu.mem
  resultValid : (resultRegion cpu).Valid
  resultCode : (resultRegion cpu).Disjoint (programRegion base)
  resultModulus : (resultRegion cpu).Disjoint (modulusRegion modulusBytes cpu)
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (scopeAt modulusBytes base cpu) cpu.mem
  leftBound : (readLimbs cpu.mem (cpu.readReg64 .x1)).value < (readLimbs cpu.mem (cpu.readReg64 .x3)).value
  rightBound : (readLimbs cpu.mem (cpu.readReg64 .x2)).value < (readLimbs cpu.mem (cpu.readReg64 .x3)).value

def Invocation.Environment {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) :=
  BorrowEnvironment (scopeAt modulusBytes base call.cpu) (fun _ => True)

private theorem readable_block {r : Region} {m : Arm64.Memory} (size : 32 ≤ r.bytes)
    (h : Readable r m) : ReadBlock m r.base := by
  have each (off : Nat) (fit : off + 8 ≤ 32) : m.canRead (r.base + BitVec.ofNat 64 off) 8 = true :=
    caller_region_read _ _ h.valid h.read off 8 (Nat.le_trans fit size)
  exact ⟨by simpa using each 0 (by decide), each 8 (by decide), each 16 (by decide), each 24 (by decide)⟩

private theorem Invocation.access {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) : Access call.cpu := by
  have write (off : Nat) (fit : off + 8 ≤ 32) :
      call.cpu.mem.canWrite (call.cpu.readReg64 .x0 + BitVec.ofNat 64 off) 8 = true :=
    caller_region_write _ _ call.resultValid call.writable off 8 fit
  exact ⟨readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.left,
    readable_block (by change 32 ≤ 32; exact Nat.le_refl _) call.right,
    readable_block call.modulusEnough call.modulus,
    ⟨by simpa using write 0 (by decide), write 8 (by decide), write 16 (by decide), write 24 (by decide)⟩⟩

def resultOf {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) : NumberBytes :=
  let s := call.cpu
  referenceBytes (encodeLimbs (readLimbs s.mem (s.readReg64 .x1)))
    (encodeLimbs (readLimbs s.mem (s.readReg64 .x2))) (encodeLimbs (readLimbs s.mem (s.readReg64 .x3)))

structure Result {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) (out : Arm64.State) : Prop where
  bytes : encodeLimbs (readLimbs out.mem (call.cpu.readReg64 .x0)) = resultOf call
  returns : out.pc = call.cpu.readReg64 .lr
  status : out.status = .Running
  abi : ModeledCPUABI call.cpu out
  frame : ∀ p, (scopeAt modulusBytes base call.cpu).protected p → ¬(resultRegion call.cpu).Contains p →
    out.mem.cells p = call.cpu.mem.cells p

private theorem result_held {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) (limb : Fin 4) (j : Fin 8) :
    (scopeAt modulusBytes base call.cpu).protected
      (call.cpu.readReg64 .x0 + BitVec.ofNat 64 (8 * limb.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ call.resultValid _ (by
    change 8 * limb.val + j.val < 32
    have := limb.isLt
    have := j.isLt
    omega)

private theorem words_eq {a b : Words} (h0 : a.low = b.low)
    (h1 : a.midLow = b.midLow) (h2 : a.midHigh = b.midHigh) (h3 : a.high = b.high) :
    a = b := by
  cases a
  cases b
  simp_all

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
private theorem scheduled {modulusBytes : Nat} {base : Word} (call : Invocation modulusBytes base) (env : call.Environment) :
    ∃ out events, Replay (program base) call.cpu code events (execute call.cpu) ∧
      ScheduledExecution (program base) env 0 call.cpu events out ∧ events.length ≤ 23 ∧
      Result call out ∧ ∀ e ∈ events, CallAccess (scopeAt modulusBytes base call.cpu) (observedAccessEvent e) := by
  let s := call.cpu
  have serial := serial_effect s call.access
  have replay := actual_run base s call.pc call.codeLoaded (serial.2.1.trans call.live)
  have preserved := decoded_register_frame nativeSaved code s (by decide +kernel)
  change (∃ events, Replay (program base) s code events (execute s)) at replay
  change Crypto.AES128CTR.ARM64.RegisterFrame nativeSaved s (execute s) at preserved
  generalize execute s = done at serial replay preserved ⊢
  obtain ⟨events, path⟩ := replay
  obtain ⟨memory, live, pc, stack⟩ := serial
  have allowed := checkStraightLine_permitted verified_code.2.1
  obtain ⟨out, schedule, cpu, cells⟩ := path.scheduled allowed env call.permissions 0 s rfl (fun _ _ => rfl)
  have reg (r : Arm64.Reg) : out.readReg64 r = done.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun t : Arm64.State => t.readReg64 r) cpu).symm
  have word (i : Fin 4) :
      out.mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i.val)) =
        wordAt (selectLimbs (readLimbs s.mem (s.readReg64 .x1)) (readLimbs s.mem (s.readReg64 .x2))
          (readLimbs s.mem (s.readReg64 .x3))) i.val := by
    rw [read64_eq_of_cells _ (fun j => (cells _ (result_held call i j)).symm),
      memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  refine ⟨out, events, path, schedule, by rw [path.event_count, verified_code.1], ⟨?_, ?_, ?_, ?_, ?_⟩,
    path.borrowed_accesses allowed call.permissions⟩
  · have limbs : readLimbs out.mem (s.readReg64 .x0) =
        selectLimbs (readLimbs s.mem (s.readReg64 .x1)) (readLimbs s.mem (s.readReg64 .x2))
          (readLimbs s.mem (s.readReg64 .x3)) := by
      apply words_eq
      · simpa [readLimbs, wordAt] using word 0
      · simpa [readLimbs, wordAt] using word 1
      · simpa [readLimbs, wordAt] using word 2
      · simpa [readLimbs, wordAt] using word 3
    rw [limbs, resultOf, referenceBytes]
    simp only [encoded_value]
    exact congrArg (toLE 32) (selectLimbs_value _ _ _ call.leftBound call.rightBound)
  · exact (congrArg Arm64.State.pc cpu).symm.trans pc
  · exact (congrArg Arm64.State.status cpu).symm.trans (live.trans call.live)
  · refine ⟨?_, (congrArg Arm64.State.sp cpu).symm.trans stack,
      (congrArg Arm64.State.vregs cpu).symm.trans preserved.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans preserved.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans preserved.threadPointer⟩
    funext i
    unfold nonvolatile
    exact (reg _).trans (preserved.regs _ (by simp [nativeSaved, BitVec.toNat_ofNat]; omega))
  · intro p held outside
    exact (cells p held).symm.trans (by
      rw [memory, writeLimbs]
      apply writeWords_outside
      exact caller_outside_delta _ call.resultValid p outside)

def specification (modulusBytes : Nat) : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Invocation modulusBytes
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => scopeAt modulusBytes base call.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound _ := 23
  scheduled := fun {base} call env events out => ScheduledExecution (program base) env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    ScheduledExecution (program base) env 0 call.cpu events out ∧ cost = events.length
  samePublic a b := PublicRegisters publicRegisters a.cpu b.cpu

theorem equal_of_extent (modulusBytes : Nat) : Stateless.Equal (specification modulusBytes).requirements := by
  refine (specification modulusBytes).equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled call env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduled b envB
    rw [← public_trace runA runB same] at scheduledB
    exact ⟨outA, outB, eventsA, eventsA.length, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost run
    exact run.1

namespace p256_mod_add
def requirements : Stateless.Requirements := (specification 104).requirements
theorem equal : Stateless.Equal requirements := equal_of_extent 104
end p256_mod_add

end Crypto.P256.ModAdd.ARM64

namespace Crypto.Secp256k1.ModAdd.ARM64.secp256k1_mod_add

def requirements := (Crypto.P256.ModAdd.ARM64.specification 104).requirements
theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.P256.ModAdd.ARM64.equal_of_extent 104

end Crypto.Secp256k1.ModAdd.ARM64.secp256k1_mod_add

namespace Crypto.Ed25519.ScalarAdd.ARM64.ed25519_scalar_add

def requirements := (Crypto.P256.ModAdd.ARM64.specification 136).requirements
theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.P256.ModAdd.ARM64.equal_of_extent 136

end Crypto.Ed25519.ScalarAdd.ARM64.ed25519_scalar_add
