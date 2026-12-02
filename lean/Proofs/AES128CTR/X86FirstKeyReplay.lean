import Proofs.AES128CTR.X86EncryptFirstKey
import Proofs.AES128CTR.X86MixTransferReplay
import Proofs.AES128CTR.X86CallData

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted)

-- This cycle uses RBP and RBX. The later AddRoundKey cycle uses RDI and RSI.
set_option maxRecDepth 8192 in
theorem first_key_fragment_checked : checkFragment .encrypt 0x20 encryptFirstKeyCycle = true := by decide +kernel

private theorem first_key_data (a : Authority) (s : Cpu) (live : s.ms = none)
    (key : DataPermitted a ⟨false, mixIndexedAddress s .rbx, 8⟩)
    (read : DataPermitted a ⟨false, mixIndexedAddress s .rbp, 8⟩)
    (write : DataPermitted a ⟨true, mixIndexedAddress s .rbp, 8⟩) :
    DataGrants a encryptFirstKeyCycle s := by
  let loaded := step (mixReadIndexed .rax .rbx) s
  have ptr : mixIndexedAddress loaded .rbp = mixIndexedAddress s .rbp := by
    rw [show loaded = _ from mix_read_indexed_effect s .rax .rbx live]
    simp (config := {decide := true}) [mixIndexedAddress, Regs.get_set_ne]
  refine ⟨⟨_, indexed_read_observation s .rax .rbx, ?_⟩,
    ⟨[⟨false, mixIndexedAddress s .rbp, 8⟩, ⟨true, mixIndexedAddress s .rbp, 8⟩], ?_, ?_⟩,
    ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, True.intro⟩
  · intro event seen
    obtain rfl := List.mem_singleton.mp seen
    exact key
  · change ctrAccesses loaded encryptFirstKeyXor = _
    simp [encryptFirstKeyXor, mixXorIndexed, ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Scale.toVal, mixIndexed, mixIndexedAddress]
    exact ptr
  · intro event seen
    rcases List.mem_cons.mp seen with rfl | second
    · exact read
    · obtain rfl := List.mem_singleton.mp second
      exact write

structure FirstKeyPermissions (a : Authority) (s : Cpu) : Prop where
  key : ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (s.regs.get .rbx) i, 8⟩
  read : ∀ i : Fin 8, DataPermitted a ⟨false, laneAddress (s.regs.get .rbp) i, 8⟩
  write : ∀ i : Fin 8, DataPermitted a ⟨true, laneAddress (s.regs.get .rbp) i, 8⟩

def firstKeyEvents (s : Cpu) : Nat → List Crypto.X86_64.Event
  | 0 => []
  | n + 1 => firstKeyEvents s n ++ observations encryptFirstKeyCycle (runFirstKey s n)

set_option maxRecDepth 8192 in
theorem first_key_loop_observed (base : Val) (a : Authority) (s : Cpu) (n : Nat) (fit : n ≤ 8)
    (live : s.ms = none) (pc : s.rip = encryptPC base 0x20) (index : s.regs.get .rcx = 0#64)
    (loop : canonical (encryptPC base 0x20) = true) (apart : FirstKeySeparation s)
    (perms : FirstKeyPermissions a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (firstKeyEvents s n) (runFirstKey s n) ∧ (firstKeyEvents s n).length = 5 * n := by
  induction n with
  | zero => exact ⟨.nil s, rfl⟩
  | succ n ih =>
    let prior := runFirstKey s n
    let i : Fin 8 := ⟨n, by omega⟩
    obtain ⟨front, headSize⟩ := ih (by omega)
    have shape := first_key_progress base s n (by omega) live pc index loop apart
    have cursor : prior.rip = encryptPC base 0x20 := by rw [shape.pc, if_pos (by omega : n < 8)]
    have source : mixIndexedAddress prior .rbx = laneAddress (s.regs.get .rbx) i := by
      rw [indexed_lane_address _ _ i shape.index, shape.regs _ (by decide) (by decide)]
    have dest : mixIndexedAddress prior .rbp = laneAddress (s.regs.get .rbp) i := by
      rw [indexed_lane_address _ _ i shape.index, shape.regs _ (by decide) (by decide)]
    have data := first_key_data a prior shape.live (by rw [source]; exact perms.key i)
      (by rw [dest]; exact perms.read i) (by rw [dest]; exact perms.write i)
    have absolute : prior.rip = CtrRoutine.encrypt.address base + BitVec.ofNat 64 0x20 := by
      rw [cursor, encryptPC, CtrRoutine.address, BitVec.add_assoc, ← BitVec.ofNat_add]
      rfl
    have back := fragment_observed first_key_fragment_checked absolute
      (front.keeps_code entry code) entry data (encrypt_first_key_cycle_effect base prior i shape.live cursor shape.index loop).2.1
    exact ⟨front.append back, by
      rw [firstKeyEvents, List.length_append, headSize, observations_length, Nat.mul_succ]
      rfl⟩

theorem first_key_loop_native (base : Val) (a : Authority) (s : Cpu) (n : Nat) (fit : n ≤ 8)
    (live : s.ms = none) (pc : s.rip = encryptPC base 0x20) (index : s.regs.get .rcx = 0#64)
    (loop : canonical (encryptPC base 0x20) = true) (apart : FirstKeySeparation s)
    (perms : FirstKeyPermissions a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (runFirstKey s n) ∧ events.length = 5 * n :=
  ⟨_, first_key_loop_observed base a s n fit live pc index loop apart perms code entry⟩

set_option maxRecDepth 8192 in
theorem first_key_loop_public (base : Val) (n : Nat) (fit : n ≤ 8) {s t : Cpu}
    (same : PublicRegisters [.rbp, .rbx, .rcx] s t) (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = encryptPC base 0x20) (index : s.regs.get .rcx = 0#64)
    (loop : canonical (encryptPC base 0x20) = true) (apartS : FirstKeySeparation s) (apartT : FirstKeySeparation t) :
    firstKeyEvents s n = firstKeyEvents t n := by
  have pcT := same.pc.symm.trans pc
  have indexT := (same.values .rcx (by simp)).symm.trans index
  induction n with
  | zero => rfl
  | succ n ih =>
    have small : n ≤ 8 := by omega
    have sRun := first_key_progress base s n small liveS pc index loop apartS
    have tRun := first_key_progress base t n small liveT pcT indexT loop apartT
    have pair : PublicRegisters [.rbp, .rbx, .rcx] (runFirstKey s n) (runFirstKey t n) := by
      refine ⟨sRun.pc.trans tRun.pc.symm, ?_⟩
      intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl
      · rw [sRun.regs .rbp (by decide) (by decide), tRun.regs .rbp (by decide) (by decide)]
        exact same.values .rbp (by simp)
      · rw [sRun.regs .rbx (by decide) (by decide), tRun.regs .rbx (by decide) (by decide)]
        exact same.values .rbx (by simp)
      · exact sRun.index.trans tRun.index.symm
    have left := (encrypt_first_key_body_effect _ sRun.live).2.1
    have right := (encrypt_first_key_body_effect _ tRun.live).2.1
    obtain ⟨body, regs⟩ := public_fragment (ops := encryptFirstKeyBody) pair (by decide +kernel) left right
    have cycle : observations encryptFirstKeyCycle (runFirstKey s n) = observations encryptFirstKeyCycle (runFirstKey t n) := by
      rw [encryptFirstKeyCycle, observations_append, observations_append, body]
      rw [mix_latch_public (-16#64) 2 regs.pc left right]
    exact congrArg₂ List.append (ih small) cycle

end Crypto.AES128CTR.X86_64
