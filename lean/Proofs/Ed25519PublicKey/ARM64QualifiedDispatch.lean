import Proofs.Ed25519PublicKey.ARM64QualifiedOpening

namespace Crypto.Ed25519.PublicKey.ARM64.Qualified

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Baseline (AccessEvent)

def mulEvents (s : State) := decodedEvents (mulSetup ++ [.bl (2384#64 - 60#64)]) s
def encodeEvents (s : State) := decodedEvents (encodeSetup ++ [.bl (3792#64 - 72#64)]) s

def mulEntry (s : State) : State :=
  linkedBranch (runDecoded mulSetup s) (2384#64 - 60#64)

def encodeEntry (s : State) : State :=
  linkedBranch (runDecoded encodeSetup s) (3792#64 - 72#64)

structure Dispatch (base : BitVec 64) (offset : Nat) (s : State) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 offset
  alive : s.status = .Running
  text : (program base).CodeLoaded s.mem

structure MulArguments (base : BitVec 64) (s entered : State) : Prop where
  pc : entered.pc = base + 2384#64
  link : entered.readReg64 .lr = base + 64#64
  alive : entered.status = .Running
  scalar : entered.readReg64 .x0 = s.sp
  point : entered.readReg64 .x1 = base + 6160#64
  result : entered.readReg64 .x2 = s.sp + 64#64
  stack : entered.sp = s.sp
  savedOutput : entered.readReg64 .x19 = s.readReg64 .x19

structure EncodeArguments (base : BitVec 64) (s entered : State) : Prop where
  pc : entered.pc = base + 3792#64
  link : entered.readReg64 .lr = base + 76#64
  alive : entered.status = .Running
  point : entered.readReg64 .x0 = s.sp + 64#64
  result : entered.readReg64 .x1 = s.readReg64 .x19
  stack : entered.sp = s.sp

set_option maxRecDepth 8192 in
theorem multiplyDispatch {base : BitVec 64} {s : State} (d : Dispatch base 48 s) :
    MulArguments base s (mulEntry s) ∧
      LinkedExecution (rootImage base) s (mulEvents s) (mulEntry s) := by
  let site := runDecoded mulSetup s
  have atCall : site.pc = base + BitVec.ofNat 64 60 := by
    change s.pc + 4#64 + 4#64 + 4#64 = _
    rw [d.pc]
    bv_omega
  have alive : site.status = .Running := d.alive
  have setup := mulSetup_effect s
  have branch := linkedBranch_effect site (2384#64 - 60#64)
  have target : (mulEntry s).pc = base + 2384#64 := by
    rw [show (mulEntry s).pc = _ from branch.target, atCall, BitVec.add_assoc]
    rfl
  have link : (mulEntry s).readReg64 .lr = base + 64#64 := by
    rw [show (mulEntry s).readReg64 .lr = _ from branch.link, atCall, BitVec.add_assoc]
    rfl
  have point : (mulEntry s).readReg64 .x1 = base + 6160#64 := by
    rw [show (mulEntry s).readReg64 .x1 = s.pc + 6112#64 from setup.2.1, d.pc, BitVec.add_assoc]
    rfl
  have before := fragment_exact (by decide +kernel : checkStraightLine program 48 mulSetup = true)
    d.pc d.text alive
  have call : LinkedExecution (rootImage base) site
      [instructionObservation (.bl (2384#64 - 60#64)) site] (mulEntry s) :=
    single (by decide +kernel) (by decide) (.call _) atCall
      (before.keeps_code d.text) alive alive
  exact ⟨⟨target, link, branch.status.trans alive, setup.1, point,
    setup.2.2.1, setup.2.2.2.1, setup.2.2.2.2.2⟩, before.append call⟩

set_option maxRecDepth 8192 in
theorem encodeDispatch {base : BitVec 64} {s : State} (d : Dispatch base 64 s) :
    EncodeArguments base s (encodeEntry s) ∧
      LinkedExecution (rootImage base) s (encodeEvents s) (encodeEntry s) := by
  let site := runDecoded encodeSetup s
  have atCall : site.pc = base + BitVec.ofNat 64 72 := by
    change s.pc + 4#64 + 4#64 = _
    rw [d.pc]
    bv_omega
  have alive : site.status = .Running := d.alive
  have setup := encodeSetup_effect s
  have branch := linkedBranch_effect site (3792#64 - 72#64)
  have target : (encodeEntry s).pc = base + 3792#64 := by
    rw [show (encodeEntry s).pc = _ from branch.target, atCall, BitVec.add_assoc]
    rfl
  have link : (encodeEntry s).readReg64 .lr = base + 76#64 := by
    rw [show (encodeEntry s).readReg64 .lr = _ from branch.link, atCall, BitVec.add_assoc]
    rfl
  have before := fragment_exact (by decide +kernel : checkStraightLine program 64 encodeSetup = true)
    d.pc d.text alive
  have call : LinkedExecution (rootImage base) site
      [instructionObservation (.bl (3792#64 - 72#64)) site] (encodeEntry s) :=
    single (by decide +kernel) (by decide) (.call _) atCall
      (before.keeps_code d.text) alive alive
  exact ⟨⟨target, link, branch.status.trans alive, setup.1, setup.2.1, setup.2.2.1⟩,
    before.append call⟩

theorem mulEvents_noWrites (s : State) (event : InstructionObservation) (seen : event ∈ mulEvents s)
    (p : BitVec 64) : ¬(observedAccessEvent event).writes p := by
  simp only [mulEvents, mulSetup, decodedEvents, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  all_goals rintro ⟨a, seen, _, _, _, _⟩
  all_goals simp [instructionObservation, dataAccesses] at seen

theorem encodeEvents_noWrites (s : State) (event : InstructionObservation) (seen : event ∈ encodeEvents s)
    (p : BitVec 64) : ¬(observedAccessEvent event).writes p := by
  simp only [encodeEvents, encodeSetup, decodedEvents, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at seen
  rcases seen with rfl | rfl | rfl
  all_goals rintro ⟨a, seen, _, _, _, _⟩
  all_goals simp [instructionObservation, dataAccesses] at seen

end Crypto.Ed25519.PublicKey.ARM64.Qualified
