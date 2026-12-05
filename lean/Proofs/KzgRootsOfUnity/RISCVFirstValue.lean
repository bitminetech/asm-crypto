import Proofs.KzgRootsOfUnity.RISCVFirst

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Kzg.FrInverse (oneWords one_words_value)
open Crypto.Kzg.FrInverse.RISCV64 (framed)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)

def initialBound := 1250 + Crypto.Kzg.FrPow.RISCV64.serialBound

def counterInit : List Op := [scalar (.addi 19 0 1) 2]

def firstEvents (base dest : Addr) :=
  (fetches base [(0x92, 4), (0x96, 4), (0x9a, 4), (0x9e, 2), (0xa0, 2)] ++
    copyEvents base dest 0 4) ++ fetches base [(0xb4, 2)]

theorem one_start_events {base : Addr} {s : CPU} (pc : s.pc = base + 0x92#64) :
    observations oneStart s = fetches base [(0x92, 4), (0x96, 4), (0x9a, 4), (0x9e, 2), (0xa0, 2)] := by
  change [[Access.fetch s.pc 4], [.fetch (s.pc + 4#64) 4], [.fetch (s.pc + 4#64 + 4#64) 4],
    [.fetch (s.pc + 4#64 + 4#64 + 4#64) 2], [.fetch (s.pc + 4#64 + 4#64 + 4#64 + 2#64) 2]] = _
  simp only [pc, BitVec.add_assoc]
  rfl

theorem counter_init_events {base : Addr} {s : CPU} (pc : s.pc = base + 0xb4#64) :
    observations counterInit s = fetches base [(0xb4, 2)] := by
  change [[Access.fetch s.pc 2]] = _
  rw [pc]
  rfl

structure FirstValue (base : Addr) (s out : CPU) (order : Nat) : Prop where
  path : ∃ events : List (List Access), events.length ≤ initialBound ∧ LinkedReplay base s events out
  pc : out.pc = base + 0xb6#64
  stack : out.reg 2#5 = locals s
  table : out.reg 9#5 = s.reg 10#5
  orderReg : out.reg 18#5 = BitVec.ofNat 64 order
  index : out.reg 19#5 = 1#64
  point : (readLimbs out.mem (locals s + 32#64)).value = Crypto.Kzg.FrInverse.encodeValue (root order)
  written : Prefix out.mem (s.reg 10#5) order 1
  saves : ∀ p, (savedArea s).Contains p → out.mem.cells p = (framed 64 s).mem.cells p

private theorem counter_effect (s : CPU) :
    runCode counterInit s = (s.put 19#5 1#64).advance 2 := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [counterInit, runCode, scalar, Op.step, Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero]
  rfl

set_option maxHeartbeats 1300000 in
theorem first_value_segment {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (value : RootValue base s t order) (two : 2 ≤ order) :
    ∃ out, FirstValue base s out order ∧ LinkedReplay base t (firstEvents base (s.reg 10#5)) out := by
  obtain ⟨_, valueBound, before⟩ := value.path
  let start := runCode oneStart t
  obtain ⟨addr, table, count, pc, mem⟩ := one_address value.pc
  have entering := fragment_replay fragment_starts.2.2.2.2.2.1 value.pc
    (before.keeps_code c.code) (before.keep_fetch c.root_fetch)
    (by exact ⟨rfl, rfl, rfl, rfl, rfl, trivial⟩)
  have arrive := before.append entering
  have zero : CopyCursor base s start start 0 (3 + 1) := by
    refine ⟨pc, ?_, ?_, count, rfl⟩
    · simpa using addr
    · have dst := table.trans value.table
      simpa using dst
  obtain ⟨u, copied⟩ := copy_loop c two arrive zero (by decide)
  obtain ⟨_, copyCount, copyPath, copyTrace⟩ := copied.path
  have run := arrive.append copyPath
  have checked : checkFragment .roots 0xb4 counterInit = true := by decide +kernel
  have setIndex := fragment_replay checked copied.pc (run.keeps_code c.code) (run.keep_fetch c.root_fetch)
    (by exact ⟨rfl, trivial⟩)
  let out := runCode counterInit u
  have kept (r : Reg) (h : r ∈ ([2#5, 9#5, 18#5] : List Reg)) : out.reg r = t.reg r := by
    have one := copied.kept r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    obtain rfl | rfl | rfl := h <;>
      exact (kept_register counterInit u _ (by decide +kernel)).trans
        (one.trans (kept_register oneStart t _ (by decide +kernel)))
  have memory : out.mem = writeWords t.mem (s.reg 10#5) (pointWord base s.mem) 4 := by
    dsimp only [out]
    rw [counter_effect, Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, copied.memory, mem]
  have first := element_valid c.tableValid (show 0 < order by omega)
  have firstBase : (element (s.reg 10#5) 0).base = s.reg 10#5 := by simp [element, outputRegion, Crypto.HMACSHA256.regionSlice]
  have firstRegion : element (s.reg 10#5) 0 = ⟨s.reg 10#5, 32⟩ := by
    change (⟨(element (s.reg 10#5) 0).base, 32⟩ : Region) = _
    rw [firstBase]
  have frame (p : Addr) (away : ¬(element (s.reg 10#5) 0).Contains p) : out.mem.cells p = t.mem.cells p := by
    rw [memory]
    apply writeWords_outside
    rw [firstRegion] at first away
    exact caller_outside_delta _ first p away
  have canonicalConstant : readLimbs out.mem (s.reg 10#5) = oneWords := by
    have read (i : Fin 4) :
        out.mem.read64 (s.reg 10#5 + BitVec.ofNat 64 (8 * i.val)) = pointWord base s.mem i.val := by
      rw [memory, Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ _ _ i.isLt (by decide)]
    have lo : out.mem.read64 (s.reg 10#5) = s.mem.read64 (oneAddress base) := by
      have original := read 0
      change out.mem.read64 (s.reg 10#5 + 0#64) = s.mem.read64 (oneAddress base + 0#64) at original
      simpa only [BitVec.add_zero] using original
    have m1 : out.mem.read64 (s.reg 10#5 + 8#64) = s.mem.read64 (oneAddress base + 8#64) := read 1
    have m2 : out.mem.read64 (s.reg 10#5 + 16#64) = s.mem.read64 (oneAddress base + 16#64) := read 2
    have hi : out.mem.read64 (s.reg 10#5 + 24#64) = s.mem.read64 (oneAddress base + 24#64) := read 3
    have all : readLimbs out.mem (s.reg 10#5) = readLimbs s.mem (oneAddress base) := by
      simp only [readLimbs, lo, m1, m2, hi]
    exact all.trans c.tableOne
  refine ⟨out, ⟨⟨_, ?_, run.append setIndex⟩, ?_, (kept _ (by simp)).trans value.stack,
    (kept _ (by simp)).trans value.table, (kept _ (by simp)).trans value.orderReg, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp only [initialBound, List.length_append, observations_length, copyCount,
      show oneStart.length = 5 from rfl, show counterInit.length = 1 from rfl]
    omega
  · dsimp only [out]
    rw [counter_effect, Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_put, copied.pc, BitVec.add_assoc]
    rfl
  · dsimp only [out]
    rw [counter_effect, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put]
    rfl
  · let rootArea : Region := ⟨locals s + 32#64, 32⟩
    have rootPlace := point_slice s
    have valid : rootArea.Valid := by
      rw [show rootArea = _ from rootPlace]
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stack_valid (by change 288 + 32 ≤ 432; decide)
    have fixed (p : Addr) (hit : rootArea.Contains p) : out.mem.cells p = t.mem.cells p := by
      have onStack : (stackArea s).Contains p := by
        apply Crypto.HMACSHA256.regionSlice_inside _ 288 32 c.stack_valid (by change 288 + 32 ≤ 432; decide)
        rwa [← rootPlace]
      exact frame p (fun dest => c.stackTable p ⟨onStack, element_contains c.tableValid (by omega) dest⟩)
    have same := Crypto.Kzg.FrInverse.RISCV64.block_read_same rootArea valid (by change 32 ≤ 32; decide)
      (m := out.mem) (n := t.mem) fixed
    exact (congrArg Crypto.P256.ModAdd.Words.value same).trans value.value
  · intro j hit
    have zero : j = 0 := by omega
    subst j
    rw [firstBase, canonicalConstant, one_words_value]
    simp [EthLib.Cryptography.Bls.Fr.powNat_zero, Crypto.Kzg.FrInverse.encode_one]
  · intro p member
    have saved := Crypto.HMACSHA256.regionSlice_inside _ _ _ c.stack_valid (by change 320 + 104 ≤ 432; decide) p member
    exact (frame p (fun hit => c.stackTable p ⟨saved, element_contains c.tableValid (by omega) hit⟩)).trans
      (value.saves p member)
  · have first := (entering.append copyPath).append setIndex
    rw [one_start_events value.pc, copyTrace, counter_init_events copied.pc] at first
    exact first

theorem first_value {base : Addr} {s t : CPU} {order : Nat} (c : Invocation base s order)
    (value : RootValue base s t order) (two : 2 ≤ order) :
    ∃ out, FirstValue base s out order := by
  obtain ⟨out, facts, _⟩ := first_value_segment c value two
  exact ⟨out, facts⟩

end Crypto.Kzg.RootsOfUnity.RISCV64
