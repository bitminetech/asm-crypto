import Proofs.KzgRootsOfUnity.Qualified.RISCVFirst

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.Qualified.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Kzg.FrInverse (oneWords one_words_value)

open Crypto.P256.ModAdd.RISCV64 (readLimbs)


def fetches (base : Addr) (sites : List (Nat × Nat)) : List (List Access) :=
  sites.map fun (off, width) => [.fetch (base + BitVec.ofNat 64 off) width]

def counterInit : List Op := [scalar (.addi 19 0 1) 2]

def firstEvents (base dest : Addr) :=
  (fetches base [(0x98, 4), (0x9c, 4), (0xa0, 4), (0xa4, 2), (0xa6, 2)] ++
    copyEvents base dest 0 4) ++ fetches base [(0xba, 2)]

theorem one_start_events {base : Addr} {s : CPU} (pc : s.pc = base + 0x98#64) :
    observations oneStart s = fetches base [(0x98, 4), (0x9c, 4), (0xa0, 4), (0xa4, 2), (0xa6, 2)] := by
  change [[Access.fetch s.pc 4], [.fetch (s.pc + 4#64) 4], [.fetch (s.pc + 4#64 + 4#64) 4],
    [.fetch (s.pc + 4#64 + 4#64 + 4#64) 2], [.fetch (s.pc + 4#64 + 4#64 + 4#64 + 2#64) 2]] = _
  simp only [pc, BitVec.add_assoc]
  rfl

theorem counter_init_events {base : Addr} {s : CPU} (pc : s.pc = base + 0xba#64) :
    observations counterInit s = fetches base [(0xba, 2)] := by
  change [[Access.fetch s.pc 2]] = _
  rw [pc]
  rfl

structure FirstValue (base : Addr) (s first out : CPU) (order : Nat) : Prop where
  path : ∃ events : List (List Access), events.length ≤ 250 + Crypto.Kzg.FrFromU64.RISCV64.stepBound +
    Crypto.Kzg.FrPow.RISCV64.serialBound ∧ LinkedReplay base s events out
  pc : out.pc = base + 0xbc#64
  stack : out.reg 2#5 = locals s
  table : out.reg 9#5 = s.reg 11#5
  orderReg : out.reg 18#5 = BitVec.ofNat 64 order
  index : out.reg 19#5 = 1#64
  point : (readLimbs out.mem (locals s + 32#64)).value = Crypto.Kzg.FrInverse.encodeValue (root order)
  written : Prefix out.mem (s.reg 11#5) order 1
  frame : ∀ p, ¬(element (s.reg 11#5) 0).Contains p → out.mem.cells p = first.mem.cells p

private theorem counter_effect (s : CPU) :
    runCode counterInit s = (s.put 19#5 1#64).advance 2 := by
  have zero : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [counterInit, runCode, scalar, Op.step, Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, zero]
  rfl

set_option maxHeartbeats 1300000 in
theorem first_value_segment {base : Addr} {s startPower t : CPU} {order : Nat} (c : ScopedInvocation base s order)
    {events : List (List Access)} (budget : events.length ≤ 210 + Crypto.Kzg.FrFromU64.RISCV64.stepBound +
      Crypto.Kzg.FrPow.RISCV64.serialBound) (before : LinkedReplay base s events t)
    (value : Powered base s startPower t order) (two : 2 ≤ order) :
    ∃ out, FirstValue base s t out order ∧ LinkedReplay base t (firstEvents base (s.reg 11#5)) out := by
  have one_start_fragment : checkFragment .roots 0x98 oneStart = true := by decide +kernel
  let start := runCode oneStart t
  obtain ⟨addr, table, count, pc, mem⟩ := one_address value.pc
  have entering := fragment_replay one_start_fragment value.pc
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
  have checked : checkFragment .roots 0xba counterInit = true := by decide +kernel
  have setIndex := fragment_replay checked copied.pc (run.keeps_code c.code) (run.keep_fetch c.root_fetch)
    (by exact ⟨rfl, trivial⟩)
  let out := runCode counterInit u
  have kept (r : Reg) (h : r ∈ ([2#5, 9#5, 18#5] : List Reg)) : out.reg r = t.reg r := by
    have one := copied.kept r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    obtain rfl | rfl | rfl := h <;>
      exact (kept_register counterInit u _ (by decide +kernel)).trans
        (one.trans (kept_register oneStart t _ (by decide +kernel)))
  have memory : out.mem = writeWords t.mem (s.reg 11#5) (pointWord base s.mem) 4 := by
    dsimp only [out]
    rw [counter_effect, Crypto.RISCV64.memory_advance, Crypto.RISCV64.memory_put, copied.memory, mem]
  have first := element_valid c.tableValid (show 0 < order by omega)
  have firstBase : (element (s.reg 11#5) 0).base = s.reg 11#5 := by simp [element, outputRegion, Crypto.HMACSHA256.regionSlice]
  have firstRegion : element (s.reg 11#5) 0 = ⟨s.reg 11#5, 32⟩ := by
    change (⟨(element (s.reg 11#5) 0).base, 32⟩ : Region) = _
    rw [firstBase]
  have frame (p : Addr) (away : ¬(element (s.reg 11#5) 0).Contains p) : out.mem.cells p = t.mem.cells p := by
    rw [memory]
    apply writeWords_outside
    rw [firstRegion] at first away
    exact caller_outside_delta _ first p away
  have canonicalConstant : readLimbs out.mem (s.reg 11#5) = oneWords := by
    have read (i : Fin 4) :
        out.mem.read64 (s.reg 11#5 + BitVec.ofNat 64 (8 * i.val)) = pointWord base s.mem i.val := by
      rw [memory, Crypto.HMACSHA256.ARM64.writeWords_word _ _ _ _ _ i.isLt (by decide)]
    have lo : out.mem.read64 (s.reg 11#5) = s.mem.read64 (oneAddress base) := by
      have original := read 0
      change out.mem.read64 (s.reg 11#5 + 0#64) = s.mem.read64 (oneAddress base + 0#64) at original
      simpa only [BitVec.add_zero] using original
    have m1 : out.mem.read64 (s.reg 11#5 + 8#64) = s.mem.read64 (oneAddress base + 8#64) := read 1
    have m2 : out.mem.read64 (s.reg 11#5 + 16#64) = s.mem.read64 (oneAddress base + 16#64) := read 2
    have hi : out.mem.read64 (s.reg 11#5 + 24#64) = s.mem.read64 (oneAddress base + 24#64) := read 3
    have all : readLimbs out.mem (s.reg 11#5) = readLimbs s.mem (oneAddress base) := by
      simp only [readLimbs, lo, m1, m2, hi]
    exact all.trans c.tableOne
  refine ⟨out, ⟨⟨_, by
    simp only [List.length_append, observations_length]
    have len : oneStart.length + counterInit.length ≤ 10 := by decide
    rw [copyTrace]
    have copying : (copyEvents base (s.reg 11#5) 0 (3 + 1)).length = 24 := rfl
    omega, run.append setIndex⟩, ?_, (kept _ (by simp)).trans value.sp,
    (kept _ (by simp)).trans value.table, (kept _ (by simp)).trans value.orderReg, ?_, ?_, ?_, ?_⟩, ?_⟩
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
      exact Crypto.HMACSHA256.regionSlice_valid _ _ _ c.stack_valid (by change 320 + 32 ≤ 480; decide)
    have fixed (p : Addr) (hit : rootArea.Contains p) : out.mem.cells p = t.mem.cells p := by
      have onStack : (stackArea s).Contains p := by
        apply Crypto.HMACSHA256.regionSlice_inside _ 320 32 c.stack_valid (by change 320 + 32 ≤ 480; decide)
        rwa [← rootPlace]
      exact frame p (fun dest => c.stackTable p ⟨onStack, element_contains c.tableValid (by omega) dest⟩)
    have same := Crypto.Kzg.FrPow.RISCV64.block_read_same rootArea valid (by change 32 ≤ 32; decide)
      (m := out.mem) (n := t.mem) fixed
    exact (congrArg Crypto.P256.ModAdd.Words.value same).trans value.value
  · intro j hit
    have zero : j = 0 := by omega
    subst j
    rw [firstBase, canonicalConstant, one_words_value]
    simp [EthLib.Cryptography.Bls.Fr.powNat_zero, Crypto.Kzg.FrInverse.encode_one]
  · exact frame
  · have first := (entering.append copyPath).append setIndex
    rw [one_start_events value.pc, copyTrace, counter_init_events copied.pc] at first
    exact first

theorem first_value {base : Addr} {s startPower t : CPU} {order : Nat} (c : ScopedInvocation base s order)
    {events : List (List Access)} (budget : events.length ≤ 210 + Crypto.Kzg.FrFromU64.RISCV64.stepBound +
      Crypto.Kzg.FrPow.RISCV64.serialBound) (before : LinkedReplay base s events t)
    (value : Powered base s startPower t order) (two : 2 ≤ order) :
    ∃ out, FirstValue base s t out order := by
  obtain ⟨out, facts, _⟩ := first_value_segment c budget before value two
  exact ⟨out, facts⟩

end Crypto.Kzg.RootsOfUnity.Qualified.RISCV64
