import Proofs.Ed25519FePow.RISCV64FreshLoopTrace

namespace Crypto.Ed25519.FePow.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode)
open Crypto.Baseline (BorrowScope)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Poly1305.RISCV64 (Op scalar execute execute_append dataEvents dataEvents_append)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside writeWords_word read64_eq_of_cells)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.X25519.Add (Words)
open Crypto.ARM64.Imported (bv_add_sub_add_left)

structure CopySpec where
  src : Reg
  dst : Reg
  start : Nat
  finish : Nat
  loadWidth : Nat
  storeWidth : Nat

def CopySpec.source (g : CopySpec) (s : CPU) : Addr := s.reg g.src + BitVec.ofNat 64 g.start
def CopySpec.target (g : CopySpec) (s : CPU) : Addr := s.reg g.dst + BitVec.ofNat 64 g.finish

def CopySpec.pair (g : CopySpec) (i : Nat) : List Op :=
  [scalar (.load .double 5 g.src (BitVec.ofNat 64 (g.start + 8 * i))) g.loadWidth,
    scalar (.store .double 5 g.dst (BitVec.ofNat 64 (g.finish + 8 * i))) g.storeWidth]

def CopySpec.code (g : CopySpec) : Nat → List Op
  | 0 => []
  | n+1 => g.code n ++ g.pair n

def CopySpec.sourceWord (g : CopySpec) (s : CPU) (i : Nat) : Addr :=
  s.mem.read64 (g.source s + BitVec.ofNat 64 (8 * i))

private theorem pair_value (g : CopySpec) (s : CPU) (i : Nat) (target : g.dst ≠ 5#5) :
    let out := execute (g.pair i) s
    out.mem = s.mem.write64 (g.target s + BitVec.ofNat 64 (8 * i)) (g.sourceWord s i) ∧
    out.pc = s.pc + BitVec.ofNat 64 (g.loadWidth + g.storeWidth) ∧
    ∀ r, r ≠ 5#5 → out.reg r = s.reg r := by
  let p := (s.advance g.loadWidth).put 5#5 (g.sourceWord s i)
  have load : (scalar (.load .double 5 g.src (BitVec.ofNat 64 (g.start + 8 * i))) g.loadWidth).step s = p := by
    change (s.advance g.loadWidth).put 5#5 (s.mem.read64 (s.reg g.src + BitVec.ofNat 64 (g.start + 8 * i))) = _
    simp only [p, CopySpec.sourceWord, CopySpec.source, BitVec.ofNat_add, BitVec.add_assoc]
  have store : (scalar (.store .double 5 g.dst (BitVec.ofNat 64 (g.finish + 8 * i))) g.storeWidth).step p =
      (p.advance g.storeWidth).write (s.mem.write64 (g.target s + BitVec.ofNat 64 (8 * i)) (g.sourceWord s i)) := by
    change (p.advance g.storeWidth).write (p.mem.write64 (p.reg g.dst + BitVec.ofNat 64 (g.finish+8 * i)) (p.reg 5#5)) = _
    simp [p, CopySpec.target, BitVec.ofNat_add, BitVec.add_assoc, Crypto.RISCV64.reg_put, Ne.symm target]
    split
    · rename_i r
      rw [r]; rfl
    · rfl
  dsimp only
  simp only [CopySpec.pair, execute, List.foldl_cons, List.foldl_nil, load, store]
  refine ⟨rfl, ?_, ?_⟩
  · change s.pc + BitVec.ofNat 64 g.loadWidth + BitVec.ofNat 64 g.storeWidth = _
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  · intro r tmp
    rw [Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance]
    dsimp only [p]
    rw [Crypto.RISCV64.reg_put, if_neg tmp, Crypto.RISCV64.reg_advance]
    split
    · rename_i clear
      rw [clear]; rfl
    · rfl

structure CopyEffect (g : CopySpec) (s out : CPU) (n : Nat) : Prop where
  memory : out.mem = writeWords s.mem (g.target s) (g.sourceWord s) n
  pc : out.pc = s.pc + BitVec.ofNat 64 ((g.loadWidth + g.storeWidth) * n)
  preserved : ∀ r, r ≠ 5#5 → out.reg r = s.reg r

theorem copy_value (g : CopySpec) (s : CPU) (src : g.src ≠ 5#5) (dst : g.dst ≠ 5#5) (n : Nat)
    (apart : ∀ i : Fin n, ∀ j : Fin 8, 8 * n ≤
      (g.source s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - g.target s).toNat) :
    CopyEffect g s (execute (g.code n) s) n := by
  induction n with
  | zero => exact ⟨rfl, by simp [CopySpec.code, execute], fun _ _ => rfl⟩
  | succ n ih =>
    let p := execute (g.code n) s
    have prev := ih (fun i j => (by omega : 8 * n ≤ 8 * (n+1)).trans (apart i.castSucc j))
    have part := pair_value g p n dst
    change CopyEffect g s (execute (g.code n ++ g.pair n) s) (n+1)
    rw [execute_append]
    have target : g.target p = g.target s := by
      simp only [CopySpec.target, show p.reg g.dst = _ from prev.preserved g.dst dst]
    have word : g.sourceWord p n = g.sourceWord s n := by
      simp only [CopySpec.sourceWord, CopySpec.source, show p.reg g.src = _ from prev.preserved g.src src,
        show p.mem = _ from prev.memory]
      exact read64_eq_of_cells _ (fun j => writeWords_outside _ _ _ _ _
        ((by omega : 8 * n ≤ 8 * (n+1)).trans (apart ⟨n, by omega⟩ j)))
    refine ⟨?_, ?_, fun r h => (part.2.2 r h).trans (prev.preserved r h)⟩
    · rw [part.1, word, target, show p.mem = _ from prev.memory]
      rfl
    · rw [part.2.1, show p.pc = _ from prev.pc, BitVec.add_assoc, Nat.mul_succ, ← BitVec.ofNat_add]

theorem copy_data (g : CopySpec) (s : CPU) (src : g.src ≠ 5#5) (dst : g.dst ≠ 5#5) (n : Nat)
    (a : Access) (present : a ∈ dataEvents (g.code n) s) :
    ∃ i < n, a = .read (g.source s + BitVec.ofNat 64 (8 * i)) .double ∨
      a = .write (g.target s + BitVec.ofNat 64 (8 * i)) .double := by
  have keep (code : Nat) (r : Reg) (notTemp : r ≠ 5#5) :
      (execute (g.code code) s).reg r = s.reg r := by
    induction code with
    | zero => rfl
    | succ n ih =>
      change (execute (g.code n ++ g.pair n) s).reg r = _
      rw [execute_append]
      exact ((pair_value g (execute (g.code n) s) n dst).2.2 r notTemp).trans ih
  induction n with
  | zero => cases present
  | succ n ih =>
    change a ∈ dataEvents (g.code n ++ g.pair n) s at present
    rw [dataEvents_append, List.mem_append] at present
    rcases present with earlier | this
    · obtain ⟨i, fit, fact⟩ := ih earlier
      exact ⟨i, by omega, fact⟩
    · let p := execute (g.code n) s
      have data : dataEvents (g.pair n) p = [.read (g.source s + BitVec.ofNat 64 (8 * n)) .double,
          .write (g.target s + BitVec.ofNat 64 (8 * n)) .double] := by
        simp [CopySpec.pair, CopySpec.source, CopySpec.target, dataEvents, scalar, Op.accesses, Op.step,
          Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
          Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
          Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
          Crypto.RISCV64.reg_advance, Ne.symm dst, show p.reg g.src = _ from keep n _ src,
          show p.reg g.dst = _ from keep n _ dst, BitVec.ofNat_add, BitVec.add_assoc]
        split
        · rename_i h
          rw [h]; rfl
        · rfl
      change a ∈ dataEvents (g.pair n) p at this
      rw [data] at this
      exact ⟨n, by omega, by simpa only [List.mem_cons, List.not_mem_nil, or_false] using this⟩

theorem words_copied {g : CopySpec} {s out : CPU} (copy : CopyEffect g s out 4) :
    fieldAt out (g.target s) = fieldAt s (g.source s) := by
  unfold fieldAt
  congr 1
  have word (i : Fin 4) :
      out.mem.read64 (g.target s + BitVec.ofNat 64 (8 * i.val)) =
        s.mem.read64 (g.source s + BitVec.ofNat 64 (8 * i.val)) := by
    rw [copy.memory]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  unfold memoryWords
  congr 1
  · have atZero := word 0
    change out.mem.read64 (g.target s + 0#64) = s.mem.read64 (g.source s + 0#64) at atZero
    simpa only [BitVec.add_zero] using atZero
  · exact word 1
  · exact word 2
  · exact word 3

def inputCopy : CopySpec := ⟨10, 2, 0, 0, 4, 2⟩
def squareCopy : CopySpec := ⟨2, 2, 64, 32, 2, 2⟩
def outputCopy : CopySpec := ⟨2, 8, 32, 0, 2, 4⟩

theorem square_copy_code : squareCopy.code 4 = powerSquareCopy := by decide +kernel

theorem square_copy_value (s : CPU) : CopyEffect squareCopy s (copiedSquare s) 4 := by
  rw [copiedSquare, ← square_copy_code]
  apply copy_value _ _ (by decide) (by decide)
  intro i j
  change 32 ≤ (s.reg 2#5 + 64#64 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val -
    (s.reg 2#5 + 32#64)).toNat
  simp only [BitVec.add_assoc, bv_add_sub_add_left]
  revert i j
  decide +kernel

theorem square_copy_field (s : CPU) :
    fieldAt (copiedSquare s) (s.reg 2#5 + 32#64) = fieldAt s (s.reg 2#5 + 64#64) := by
  change fieldAt (copiedSquare s) (squareCopy.target s) = fieldAt s (squareCopy.source s)
  exact words_copied (square_copy_value s)

theorem copy_grants {g : CopySpec} {s : CPU} (src : g.src ≠ 5#5) (dst : g.dst ≠ 5#5)
    (read : ∀ j : Fin 4, ExponentWordMemory s (g.source s + BitVec.ofNat 64 (8 * j.val)))
    (write : ∀ j : Fin 4, let a := Access.write (g.target s + BitVec.ofNat 64 (8 * j.val)) .double
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (a : Access) (present : a ∈ dataEvents (g.code 4) s) :
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  obtain ⟨j, fit, rfl | rfl⟩ := copy_data g s src dst 4 a present
  · have word := read ⟨j, fit⟩
    refine ⟨?_, word.ram⟩
    change (((g.source s + BitVec.ofNat 64 (8 * j)).toNat % 8 == 0) &&
      s.mem.canRead (g.source s + BitVec.ofNat 64 (8 * j)) 8) = true
    rw [word.aligned, word.read]
    rfl
  · exact write ⟨j, fit⟩

theorem square_copy_trace {base : Addr} {s : CPU} {scope : BorrowScope}
    (text : CallerText instructions base 196 s) (pc : s.pc = base + 116#64)
    (even : base.toNat % 2 = 0) (area : ByteArea s (s.reg 2#5) 96)
    (rights : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode powerSquareCopy s) (copiedSquare s) := by
  have reads (j : Fin 4) : ExponentWordMemory s (squareCopy.source s + BitVec.ofNat 64 (8 * j.val)) := by
    have word := area.slice (64 + 8 * j.val) 8 (by have := j.isLt; omega) (by omega) (by decide)
    change ByteArea s (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * j.val)) 8 at word
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at word
    exact ⟨word.ram, word.aligned, word.readable⟩
  have writes (j : Fin 4) : let a := Access.write (squareCopy.target s + BitVec.ofNat 64 (8 * j.val)) .double
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    have word := area.writeWord (32 + 8 * j.val) (by have := j.isLt; omega) (by omega)
    simp only [BitVec.ofNat_add, ← BitVec.add_assoc] at word
    exact word
  have grants (a : Access) (present : a ∈ dataEvents powerSquareCopy s) :
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [← square_copy_code] at present
    exact copy_grants (by decide) (by decide) reads writes a present
  apply trace_from_window 46 8 powerSquareCopy text even pc
    (by decide +kernel) (by unfold Crypto.RISCV64.SailPort.ChunkPacked; decide +kernel)
    grants (by decide +kernel) (by decide +kernel) ?_ rights
  intro m j profile fit
  apply Crypto.RISCV64.SailPort.ed25519fepowsquarecopyDecodeAtStarts m profile j
  rw [← Option.some.inj Crypto.RISCV64.SailPort.ed25519fepowsquarecopyDecodeStartsComplete]
  exact List.mem_range.mpr fit

end Crypto.Ed25519.FePow.RISCV64
