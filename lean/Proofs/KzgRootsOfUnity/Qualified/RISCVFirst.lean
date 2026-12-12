import Proofs.KzgRootsOfUnity.Qualified.RISCVOneLoop

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_region_write caller_outside_delta)
open Crypto.Kzg.FrInverse (oneWords)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)

def pointWord (base : Addr) (mem : Arm64.Memory) (i : Nat) : Addr :=
  mem.read64 (oneAddress base + BitVec.ofNat 64 (8 * i))

structure CopyCursor (base : Addr) (s initial t : CPU) (i n : Nat) : Prop where
  pc : t.pc = base + 0xa8#64
  source : t.reg 29#5 = oneAddress base + BitVec.ofNat 64 (8 * i)
  dest : t.reg 30#5 = s.reg 11#5 + BitVec.ofNat 64 (8 * i)
  count : t.reg 7#5 = BitVec.ofNat 64 n
  memory : t.mem = writeWords initial.mem (s.reg 11#5) (pointWord base s.mem) i

def copyStepEvents (base dest : Addr) (i : Nat) : List (List Access) :=
  [[.fetch (base + 0xa8#64) 4, .read (oneAddress base + BitVec.ofNat 64 (8 * i)) .double],
   [.fetch (base + 0xac#64) 4, .write (dest + BitVec.ofNat 64 (8 * i)) .double],
   [.fetch (base + 0xb0#64) 2], [.fetch (base + 0xb2#64) 2],
   [.fetch (base + 0xb4#64) 2], [.fetch (base + 0xb6#64) 4]]

def copyEvents (base dest : Addr) (i : Nat) : Nat → List (List Access)
  | 0 => []
  | n + 1 => copyStepEvents base dest i ++ copyEvents base dest (i + 1) n

private theorem copy_step_events {base : Addr} {s initial t : CPU} {i n : Nat}
    (c : CopyCursor base s initial t i n) :
    observations oneLoop t = copyStepEvents base (s.reg 11#5) i := by
  simp (config := {decide := true}) [copyStepEvents, oneLoop, observations, Op.accesses, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.accesses, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, c.pc, c.source, c.dest, BitVec.add_assoc]
  all_goals rfl

structure CopyResult (base : Addr) (s initial start out : CPU) (i n : Nat) : Prop where
  path : ∃ events, events.length = 6 * n ∧ LinkedReplay base start events out ∧ events = copyEvents base (s.reg 11#5) i n
  pc : out.pc = base + 0xba#64
  memory : out.mem = writeWords initial.mem (s.reg 11#5) (pointWord base s.mem) 4
  kept : ∀ r ∈ ([2#5, 9#5, 18#5] : List Reg), out.reg r = start.reg r

private theorem word_aligned {p : Addr} (align : p.toNat % 8 = 0) (i : Nat) :
    (p + BitVec.ofNat 64 (8 * i)).toNat % 8 = 0 := by
  apply add_aligned_8 align
  rw [BitVec.toNat_ofNat]
  omega

private theorem copy_fragment : checkFragment .roots 0xa8 oneLoop = true := by decide +kernel

private theorem copy_step_path {base : Addr} {s initial t : CPU} {order i n : Nat}
    (c : ScopedInvocation base s order) {events : List (List Access)} (walk : LinkedReplay base s events t)
    (cursor : CopyCursor base s initial t i n) (fits : i < 4) (two : 2 ≤ order) :
    LinkedReplay base t (observations oneLoop t) (runCode oneLoop t) ∧
      (runCode oneLoop t).mem = writeWords initial.mem (s.reg 11#5) (pointWord base s.mem) (i + 1) := by
  have pool : rootOnePool base ∈ constants base s := by simp [constants]
  have inPool : 8 * i + 8 ≤ (rootOnePool base).bytes := by change 8 * i + 8 ≤ 32; omega
  have oneAligned : (oneAddress base).toNat % 8 = 0 := add_aligned_8 c.codeAligned (by decide +kernel)
  have readable : (Access.read (t.reg 29#5) .double).permitted t.mem = true := by
    rw [cursor.source]
    simp only [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes,
      word_aligned oneAligned i, beq_self_eq_true, Bool.true_and]
    exact c.pool_read_word walk pool (8 * i) inPool
  have writable : (Access.write (t.reg 30#5) .double).permitted t.mem = true := by
    rw [cursor.dest]
    simp only [Crypto.RISCV64.Access.permitted, Crypto.RISCV64.Width.bytes,
      word_aligned c.tableAlign i, beq_self_eq_true, Bool.true_and]
    rw [walk.keeps_writable]
    exact caller_region_write s.mem _ c.tableValid c.tableWrite (8 * i) 8
      (by change 8 * i + 8 ≤ 32 * order; omega)
  have path := fragment_replay copy_fragment cursor.pc
    (walk.keeps_code c.code) (walk.keep_fetch c.root_fetch) (copy_access t readable writable)
  have sourceWord := c.pool_word walk pool (8 * i) inPool
  refine ⟨path, ?_⟩
  rw [(copy_once t).memory, cursor.dest, cursor.source]
  change t.mem.read64 (oneAddress base + BitVec.ofNat 64 (8 * i)) =
      s.mem.read64 (oneAddress base + BitVec.ofNat 64 (8 * i)) at sourceWord
  rw [sourceWord, cursor.memory]
  rfl

set_option maxHeartbeats 1800000 in
theorem copy_loop {base : Addr} {s initial t : CPU} {order i n : Nat}
    (c : ScopedInvocation base s order) (two : 2 ≤ order) {events : List (List Access)}
    (walk : LinkedReplay base s events t)
    (cursor : CopyCursor base s initial t i (n + 1)) (total : i + (n + 1) = 4) :
    ∃ out, CopyResult base s initial t out i (n + 1) := by
  induction n generalizing t i events with
  | zero =>
    obtain ⟨path, memory⟩ := copy_step_path c walk cursor (by omega) two
    have done : t.reg 7#5 = 1#64 := cursor.count
    have finalPc := (copy_once t).pc
    rw [if_pos done, cursor.pc, BitVec.add_assoc] at finalPc
    refine ⟨_, ⟨_, rfl, path, by simpa [copyEvents] using copy_step_events cursor⟩, finalPc, ?_, ?_⟩
    · rw [memory, show i + 1 = 4 by omega]
    · intro r member
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> exact kept_register _ _ _ (by decide +kernel)
  | succ n ih =>
    obtain ⟨path, memory⟩ := copy_step_path c walk cursor (by omega) two
    let next := runCode oneLoop t
    have facts := copy_once t
    have notLast : t.reg 7#5 ≠ 1#64 := by
      intro bad
      have equal := congrArg BitVec.toNat (cursor.count.symm.trans bad)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n + 1 + 1 < 2 ^ 64)] at equal
      change n + 1 + 1 = 1 at equal
      omega
    have more : CopyCursor base s initial next (i + 1) (n + 1) := by
      refine ⟨?_, ?_, ?_, ?_, memory⟩
      · rw [facts.pc, if_neg notLast, cursor.pc]
      · rw [facts.source, cursor.source, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      · rw [facts.dest, cursor.dest, BitVec.add_assoc, ← BitVec.ofNat_add]
        congr 2
      · rw [facts.count, cursor.count, BitVec.ofNat_add]
        rw [BitVec.add_sub_cancel]
    obtain ⟨out, after⟩ := ih (walk.append path) more (by omega)
    obtain ⟨trace, len, finishing, normalized⟩ := after.path
    refine ⟨out, ⟨_, ?_, path.append finishing, ?_⟩, after.pc, after.memory, ?_⟩
    · have length : (observations oneLoop t).length = 6 := rfl
      rw [List.length_append, len, length]
      omega
    · rw [copy_step_events cursor, normalized]
      rfl
    · intro r member
      apply (after.kept r member).trans
      simp only [List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl <;> exact kept_register _ _ _ (by decide +kernel)

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
