import Proofs.AES128CTR.X86MixTransferLoop
import Proofs.AES128CTR.X86PublicFragment
import Proofs.Poly1305.X86BlocksAccess

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted)
open Crypto.X86_64 (Event)

theorem mix_at (base : Val) (off : Nat) :
    mixPC base off = CtrRoutine.mix.address base + BitVec.ofNat 64 off := by
  unfold mixPC CtrRoutine.address
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem mix_transfer_checked (addKey : Bool) :
    checkFragment .mix (transferPC addKey) (transferCode addKey) = true ∧
      checkFragment .mix (transferPC addKey + 8) (mixLatch (-15#64) 2) = true := by
  cases addKey <;> decide +kernel

theorem mix_gate_public (displacement : Val) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (mixColumnGate displacement) s = observations (mixColumnGate displacement) t := by
  let test : Instr := ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩
  let jump : Instr := ⟨.jcc .e displacement, 2⟩
  have live (u : Cpu) (active : u.ms = none) : (execute [test] u).ms = none := by
    change (step test u).ms = none
    rw [show test = _ from rfl, step_test_reg_reg .q .rdx .rdx active]
    exact active
  change observations ([test] ++ [jump]) s = observations ([test] ++ [jump]) t
  exact public_final_instruction (known := []) ⟨pc, by simp⟩ (by decide +kernel) (live s liveS) (live t liveT) (fun _ => rfl)

theorem mix_latch_public (displacement : Val) (bytes : Nat) {s t : Cpu} (pc : s.rip = t.rip)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    observations (mixLatch displacement bytes) s = observations (mixLatch displacement bytes) t := by
  let increment : Instr := ⟨.un .inc .d (.reg .rcx), 2⟩
  let compare : Instr := ⟨.bin .cmp .d (.reg .rcx) (.imm 8#64), 3⟩
  let jump : Instr := ⟨.jcc .b displacement, bytes⟩
  have live (u : Cpu) (active : u.ms = none) : (execute [increment, compare] u).ms = none := by
    change (step compare (step increment u)).ms = none
    have incrementLive : (step increment u).ms = none := by
      rw [show increment = _ from rfl, step_inc_reg .d .rcx active]
      exact active
    rw [show compare = _ from rfl, step_cmp_reg_imm .d .rcx 8#64 incrementLive]
    exact incrementLive
  change observations ([increment, compare] ++ [jump]) s = observations ([increment, compare] ++ [jump]) t
  exact public_final_instruction (known := []) ⟨pc, by simp⟩ (by decide +kernel) (live s liveS) (live t liveT) (fun _ => rfl)

theorem indexed_read_observation (s : Cpu) (dst base : GPR) :
    ctrAccesses s (mixReadIndexed dst base) = some [⟨false, mixIndexedAddress s base, 8⟩] := by
  simp [mixReadIndexed, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, mixIndexedAddress, mixIndexed, Ea.addr, Ea.offset, Scale.toVal]

private theorem transfer_data (a : Authority) (s : Cpu) (addKey : Bool) (live : s.ms = none)
    (source : DataPermitted a ⟨false, mixIndexedAddress s (transferSourceRegister addKey), 8⟩)
    (readDest : addKey = true → DataPermitted a ⟨false, mixIndexedAddress s .rdi, 8⟩)
    (writeDest : DataPermitted a ⟨true, mixIndexedAddress s .rdi, 8⟩) :
    DataGrants a (transferCode addKey) s := by
  let loaded := step (mixReadIndexed .rax (transferSourceRegister addKey)) s
  have ptr : mixIndexedAddress loaded .rdi = mixIndexedAddress s .rdi := by
    rw [show loaded = _ from mix_read_indexed_effect s .rax (transferSourceRegister addKey) live]
    simp (config := {decide := true}) [mixIndexedAddress, Regs.get_set_ne]
  unfold transferCode
  refine ⟨⟨_, indexed_read_observation s .rax _, ?_⟩, ?_, True.intro⟩
  · intro data appears
    obtain rfl := List.mem_singleton.mp appears
    exact source
  · cases addKey with
    | false =>
      refine ⟨[⟨true, mixIndexedAddress s .rdi, 8⟩], ?_, ?_⟩
      · change ctrAccesses loaded (mixWriteIndexed .rdi .rax) = _
        simp [mixWriteIndexed, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
          Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, mixIndexed, mixIndexedAddress]
        exact ptr
      · intro data appears
        obtain rfl := List.mem_singleton.mp appears
        exact writeDest
    | true =>
      refine ⟨[⟨false, mixIndexedAddress s .rdi, 8⟩, ⟨true, mixIndexedAddress s .rdi, 8⟩], ?_, ?_⟩
      · change ctrAccesses loaded (mixXorIndexed .rdi .rax) = _
        simp [mixXorIndexed, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
          Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, mixIndexed, mixIndexedAddress]
        exact ptr
      · intro data appears
        rcases List.mem_cons.mp appears with rfl | later
        · exact readDest rfl
        · obtain rfl := List.mem_singleton.mp later
          exact writeDest

def transferStepEvents (s : Cpu) (addKey : Bool) : List Event :=
  observations (transferCode addKey) s ++ observations (mixLatch (-15#64) 2) (execute (transferCode addKey) s)

def transferLoopEvents (s : Cpu) (addKey : Bool) : Nat → List Event
  | 0 => []
  | n + 1 => transferLoopEvents s addKey n ++ transferStepEvents (runTransfers s addKey n) addKey

set_option maxRecDepth 8192 in
private theorem transfer_step_native (base : Val) (a : Authority) (s : Cpu) (addKey : Bool) (i : Fin 8)
    (live : s.ms = none) (pc : s.rip = mixPC base (transferPC addKey)) (index : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (loop : canonical (mixPC base (transferPC addKey)) = true)
    (source : DataPermitted a ⟨false, mixIndexedAddress s (transferSourceRegister addKey), 8⟩)
    (readDest : addKey = true → DataPermitted a ⟨false, mixIndexedAddress s .rdi, 8⟩)
    (writeDest : DataPermitted a ⟨true, mixIndexedAddress s .rdi, 8⟩)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (transferStepEvents s addKey) (transferStep addKey s) ∧ (transferStepEvents s addKey).length = 5 := by
  let body := execute (transferCode addKey) s
  obtain ⟨_, active, pos, _⟩ := transfer_body_effect s addKey live
  have front := fragment_observed (mix_transfer_checked addKey).1 (pc.trans (mix_at base _))
    code entry (transfer_data a s addKey live source readDest writeDest) active
  have prepared : body.rip = mixPC base (transferPC addKey + 8) := by
    rw [show body.rip = _ from pos, pc, mix_pc_add]
  have data : DataGrants a (mixLatch (-15#64) 2) body :=
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  have status := (transfer_step_effect s base addKey i live pc index loop).2.1
  have back := fragment_observed (mix_transfer_checked addKey).2 (prepared.trans (mix_at base _))
    (front.keeps_code entry code) entry data status
  refine ⟨front.append back, ?_⟩
  simp only [transferStepEvents, List.length_append, observations_length]
  cases addKey <;> rfl

structure TransferPermissions (a : Authority) (s : Cpu) (addKey : Bool) : Prop where
  source : ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (s.regs.get (transferSourceRegister addKey)) i, 8⟩
  read : addKey = true → ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (s.regs.get .rdi) i, 8⟩
  write : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (s.regs.get .rdi) i, 8⟩

attribute [local irreducible] transferStep

set_option maxRecDepth 8192 in
theorem transfer_loop_observed (base : Val) (a : Authority) (s : Cpu) (addKey : Bool) (n : Nat) (fit : n ≤ 8)
    (live : s.ms = none) (pc : s.rip = mixPC base (transferPC addKey)) (index : s.regs.get .rcx = 0#64)
    (loop : canonical (mixPC base (transferPC addKey)) = true) (apart : TransferSeparation s addKey)
    (perms : TransferPermissions a s addKey) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (transferLoopEvents s addKey n) (runTransfers s addKey n) ∧
      (transferLoopEvents s addKey n).length = 5 * n := by
  induction n with
  | zero => exact ⟨.nil s, rfl⟩
  | succ n ih =>
    let prior := runTransfers s addKey n
    let i : Fin 8 := ⟨n, by omega⟩
    obtain ⟨front, headSize⟩ := ih (by omega)
    have state := transfer_progress base s addKey n (by omega) live index pc loop apart
    have cursor : prior.rip = mixPC base (transferPC addKey) := by rw [state.pc, if_pos (by omega : n < 8)]
    have source : mixIndexedAddress prior (transferSourceRegister addKey) =
        laneAddress (s.regs.get (transferSourceRegister addKey)) i := by
      rw [indexed_lane_address prior _ i state.count, state.regs _ (by cases addKey <;> decide) (by cases addKey <;> decide)]
    have target : mixIndexedAddress prior .rdi = laneAddress (s.regs.get .rdi) i := by
      rw [indexed_lane_address prior _ i state.count, state.regs _ (by decide) (by decide)]
    obtain ⟨back, tailSize⟩ := transfer_step_native base a prior addKey i state.live cursor state.count loop
      (by rw [source]; exact perms.source i) (fun h => by rw [target]; exact perms.read h i) (by rw [target]; exact perms.write i)
      (front.keeps_code entry code) entry
    change (transferStepEvents (runTransfers s addKey n) addKey).length = 5 at tailSize
    exact ⟨front.append back, by rw [transferLoopEvents, List.length_append, headSize, tailSize, Nat.mul_succ]⟩

theorem transfer_loop_native (base : Val) (a : Authority) (s : Cpu) (addKey : Bool) (n : Nat) (fit : n ≤ 8)
    (live : s.ms = none) (pc : s.rip = mixPC base (transferPC addKey)) (index : s.regs.get .rcx = 0#64)
    (loop : canonical (mixPC base (transferPC addKey)) = true) (apart : TransferSeparation s addKey)
    (perms : TransferPermissions a s addKey) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (runTransfers s addKey n) ∧ events.length = 5 * n :=
  ⟨_, transfer_loop_observed base a s addKey n fit live pc index loop apart perms code entry⟩

def transferPublicRegisters (addKey : Bool) : List GPR := [.rdi, .rcx, transferSourceRegister addKey]

private theorem transfer_step_public (addKey : Bool) {s t : Cpu}
    (same : PublicRegisters (transferPublicRegisters addKey) s t)
    (liveS : s.ms = none) (liveT : t.ms = none) :
    transferStepEvents s addKey = transferStepEvents t addKey := by
  have left := (transfer_body_effect s addKey liveS).2.1
  have right := (transfer_body_effect t addKey liveT).2.1
  have check : checkPublicFragment (transferPublicRegisters addKey) (transferCode addKey) = true :=
    by cases addKey <;> decide +kernel
  obtain ⟨first, state⟩ := public_fragment same check left right
  exact congrArg₂ List.append first (mix_latch_public (-15#64) 2 state.pc left right)

set_option maxRecDepth 8192 in
theorem transfer_loop_public (base : Val) (addKey : Bool) (n : Nat) (fit : n ≤ 8) {s t : Cpu}
    (same : PublicRegisters (transferPublicRegisters addKey) s t)
    (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = mixPC base (transferPC addKey)) (zero : s.regs.get .rcx = 0#64)
    (loop : canonical (mixPC base (transferPC addKey)) = true)
    (apartS : TransferSeparation s addKey) (apartT : TransferSeparation t addKey) :
    transferLoopEvents s addKey n = transferLoopEvents t addKey n := by
  have pcT := same.pc.symm.trans pc
  have zeroT := (same.values .rcx (by simp [transferPublicRegisters])).symm.trans zero
  induction n with
  | zero => rfl
  | succ n ih =>
    have smaller : n ≤ 8 := by omega
    have left := transfer_progress base s addKey n smaller liveS zero pc loop apartS
    have right := transfer_progress base t addKey n smaller liveT zeroT pcT loop apartT
    have state : PublicRegisters (transferPublicRegisters addKey) (runTransfers s addKey n) (runTransfers t addKey n) := by
      refine ⟨left.pc.trans right.pc.symm, ?_⟩
      intro r member
      by_cases index : r = .rcx
      · rw [index]; exact left.count.trans right.count.symm
      · have keep : r ≠ .rax := by
          simp only [transferPublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl
          · decide
          · decide
          · cases addKey <;> decide
        rw [left.regs r keep index, right.regs r keep index]
        exact same.values r member
    exact congrArg₂ List.append (ih smaller) (transfer_step_public addKey state left.live right.live)

end Crypto.AES128CTR.X86_64
