import Proofs.BlsFp12Frobenius.RISCVReturn

namespace Crypto.BlsFp12Frobenius.RISCV64

open Crypto.RISCV64 (CPU Addr Access reg_advance reg_put)
open Crypto.BlsFp12Conjugate.RISCV64 (source target copyLoop)
open Crypto.Poly1305.RISCV64 (frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)
open Crypto.Poly1305.RISCV64 (savedOffset)

structure SamePublic (s t : CPU) : Prop where
  stack : s.reg 2#5 = t.reg 2#5
  input : RISCV64.input s = RISCV64.input t
  output : RISCV64.output s = RISCV64.output t
  link : s.reg 1#5 = t.reg 1#5

theorem SamePublic.temp {s t : CPU} (same : SamePublic s t) : scratch s = scratch t := by
  unfold scratch
  rw [same.stack]

def fetchEvent (pc : Addr) (width : Nat) : List Observation := [.native (.fetch pc width)]

def pureTrace (pc : Addr) : List Op → List (List Observation)
  | [] => []
  | i :: rest => fetchEvent pc i.width :: pureTrace (pc + BitVec.ofNat 64 i.width) rest

def linearPrefix : List Op → Bool
  | [] => true
  | i :: rest => (rest.isEmpty || i.linear) && linearPrefix rest

theorem pure_observed (s : CPU) (code : List Op)
    (linear : linearPrefix code = true)
    (noData : ∀ i ∈ code, ∀ t : CPU, i.accesses t = fetchEvent t.pc i.width) :
    observations code s = pureTrace s.pc code := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp linear
    change op.accesses s :: observations tail (op.step s) = _
    rw [noData op List.mem_cons_self]
    cases tail with
    | nil => rfl
    | cons n more =>
      have pc := op.linear_pc (by simpa using head) s
      rw [ih (op.step s) rest (fun i hi => noData i (List.mem_cons_of_mem _ hi)), pc]
      rfl

theorem pure_fragments (s : CPU) :
    observations copySetup s = pureTrace s.pc copySetup ∧
    observations readyNegate s = pureTrace s.pc readyNegate ∧
    observations [callNegate] s = pureTrace s.pc [callNegate] ∧
    observations readyMultiply s = pureTrace s.pc readyMultiply ∧
    observations [callMultiply] s = pureTrace s.pc [callMultiply] ∧
    observations count s = pureTrace s.pc count := by
  refine ⟨pure_observed _ _ (by decide +kernel) ?_,
    pure_observed _ _ (by decide +kernel) ?_, pure_observed _ _ (by decide +kernel) ?_,
    pure_observed _ _ (by decide +kernel) ?_, pure_observed _ _ (by decide +kernel) ?_,
    pure_observed _ _ (by decide +kernel) ?_⟩ <;>
    intro i h t <;> simp only [copySetup, readyNegate, readyMultiply, count, List.mem_cons, List.not_mem_nil, or_false] at h
  · rcases h with rfl | rfl | rfl <;> rfl
  · rcases h with rfl | rfl <;> rfl
  · subst i; rfl
  · rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl
  · subst i; rfl
  · rcases h with rfl | rfl | rfl <;> rfl

def indexTrace (base : Addr) (i : Fin 6) : List (List Observation) :=
  [fetchEvent (base + 42#64) 4, fetchEvent (base + 46#64) 4,
   fetchEvent (base + 50#64) 4, fetchEvent (base + 54#64) 2,
   [.native (.fetch (base + 56#64) 4), .halfwordRead (positionAddr base i)],
   [.native (.fetch (base + 60#64) 4), .halfwordRead (positionAddr base i + 2#64)],
   fetchEvent (base + 64#64) 4]

private theorem index_bits (i : Fin 6) : BitVec.ofNat 64 i.val <<< 2 = BitVec.ofNat 64 (4 * (i : Nat)) := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem index_observed {base : Addr} {initial s : CPU} (i : Fin 6)
    (ready : Pointers base initial s i.val) (pc : s.pc = base + 42#64) :
    observations addresses s = indexTrace base i := by
  have delta : 42#64 + (0x6000#64 + 950#64) = BitVec.ofInt 64 riscvPositionsDelta := by decide +kernel
  simp (config := {decide := true}) [observations, indexTrace, addresses, fetchEvent, positionAddr, positions,
    scalarOp, Op.width, Op.accesses, Op.step, Crypto.AES128CTR.RISCV64.Op.width, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.width, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses, reg_put, reg_advance, pc,
    delta, ready.count, index_bits, BitVec.add_assoc]

def copyEvents (pc src dest : Addr) : List (List Observation) :=
  [[.native (.fetch pc 4), .native (.read src .double)],
   [.native (.fetch (pc + 4#64) 4), .native (.write dest .double)],
    fetchEvent (pc + 8#64) 2, fetchEvent (pc + 10#64) 2, fetchEvent (pc + 12#64) 2, fetchEvent (pc + 14#64) 4]

theorem copy_observed (s : CPU) : observations copy s = copyEvents s.pc (source s) (target s) := by
  simp [observations, copy, copyLoop, copyEvents, fetchEvent, source, target,
    Op.width, Op.accesses, Op.step, Crypto.AES128CTR.RISCV64.Op.width, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.width, Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.width, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.width, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses, reg_put, reg_advance, BitVec.add_assoc]

def copyPublic (pc src dst : Addr) : Nat → List (List Observation)
  | 0 => []
  | n+1 => copyPublic pc src dst n ++
    copyEvents pc (src + BitVec.ofNat 64 (8*n)) (dst + BitVec.ofNat 64 (8*n))

theorem copied_observed {base : Addr} (c : Invocation base) {s : CPU} (i : Fin 6)
    (src : source s = laneAddr (input c.cpu) i) (dst : target s = scratch c.cpu)
    (six : s.reg 7#5 = 6#64) (n : Nat) (fit : n ≤ 6) :
    copyTrace s n = copyPublic s.pc (source s) (target s) n := by
  let geo := copy_layout c i
  induction n with
  | zero => rfl
  | succ n ih =>
    have facts := copy_prefix_effect s six (dst.symm ▸ geo.dst) (src.symm ▸ geo.src)
      (.inr (src.symm ▸ dst.symm ▸ geo.separate)) n (by omega)
    simp only [copyTrace, copyPublic, ih (by omega), copy_observed, facts.pc, facts.src, facts.dst, if_neg (by omega : n ≠ 6)]

def spillEvents (pc sp : Addr) : List FrameSlot → List (List Observation)
  | [] => []
  | slot :: rest =>
    [.native (.fetch pc 2), .native (.write (sp + savedOffset 96 slot) .double)] ::
      spillEvents (pc + 2#64) sp rest

def reloadEvents (pc sp : Addr) : List FrameSlot → List (List Observation)
  | [] => []
  | slot :: rest =>
    [.native (.fetch pc 2), .native (.read (sp + savedOffset 96 slot) .double)] ::
      reloadEvents (pc + 2#64) sp rest

theorem spill_observed (slots : List FrameSlot) (s : CPU) :
    observations (spillOps slots) s = spillEvents s.pc (s.reg 2#5) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    let op := scalarOp (.store .double slot.register 2#5 (savedOffset 96 slot)) 2
    change op.accesses s :: observations (spillOps tail) (op.step s) = _
    rw [ih]
    rfl

theorem reload_observed (slots : List FrameSlot) (s : CPU) (allowed : ∀ slot ∈ slots, slot ∈ frameSlots) :
    observations (reloadOps slots) s = reloadEvents s.pc (s.reg 2#5) slots := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    let op := scalarOp (.load .double slot.register 2#5 (savedOffset 96 slot)) 2
    have keep : op.keeps 2#5 = true := by
      exact List.all_eq_true.mp (show frameSlots.all (fun slot =>
        (scalarOp (.load .double slot.register 2#5 (savedOffset 96 slot)) 2).keeps 2#5) = true by decide +kernel)
        slot (allowed slot List.mem_cons_self)
    have sp := op.keeps_reg s _ keep
    change op.accesses s :: observations (reloadOps tail) (op.step s) = _
    rw [ih (op.step s) (fun other h => allowed other (List.mem_cons_of_mem _ h)), sp]
    rfl

def capturePublic (pc sp : Addr) : List (List Observation) :=
  (fetchEvent pc 2 :: spillEvents (pc + 2#64) (sp - 208#64) frameSlots) ++ pureTrace (pc + 28#64) captureArgs

theorem observed_capture (s : CPU) : observations capture s = capturePublic s.pc (s.reg 2#5) := by
  have exactOps : capture = (reserve :: spillOps frameSlots) ++ captureArgs := by decide +kernel
  rw [exactOps, observe_append]
  change (_ :: observations (spillOps frameSlots) (reserve.step s)) ++ _ = _
  rw [spill_observed, pure_observed _ _ (by decide +kernel)]
  · have pc := linear_run (reserve :: spillOps frameSlots) s (by decide +kernel)
    have sp : (reserve.step s).reg 2#5 = s.reg 2#5 - 208#64 := by
      unfold reserve scalarOp Op.step
      change (((s.advance 2).put 2#5 (s.reg 2#5 + (-208#64))).reg 2#5) = _
      simp (config := {decide := true}) [reg_put, BitVec.sub_eq_add_neg]
    rw [sp, pc]
    rfl
  · intro i h t
    simp only [captureArgs, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> rfl

def leavePublic (pc sp : Addr) : List (List Observation) :=
  reloadEvents pc sp frameSlots ++ [fetchEvent (pc + 26#64) 2, fetchEvent (pc + 28#64) 2]

theorem observed_leave (s : CPU) : observations leave s = leavePublic s.pc (s.reg 2#5) := by
  have exactOps : leave = reloadOps frameSlots ++ [release, scalarOp .ret 2] := by decide +kernel
  rw [exactOps, observe_append, reload_observed _ _ (fun _ h => h)]
  rw [pure_observed _ _ (by decide +kernel)]
  · have pc := linear_run (reloadOps frameSlots) s (by decide +kernel)
    have size : ((reloadOps frameSlots).map Op.width).sum = 26 := by decide +kernel
    rw [pc, size]
    change reloadEvents s.pc (s.reg 2#5) frameSlots ++
      [fetchEvent (s.pc + 26#64) 2, fetchEvent (s.pc + 26#64 + 2#64) 2] = _
    rw [BitVec.add_assoc]
    rfl
  · intro i h t
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl

end Crypto.BlsFp12Frobenius.RISCV64
