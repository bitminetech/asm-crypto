import Proofs.SHA512Block.X86SeedUpdateLoop

namespace Crypto.SHA512OneShot.X86_64

open Crypto.SHA512Block.X86_64 (copyIteration copyTested copyIteration_effect copyTest_effect)

open X86
open Crypto.ARM64.Imported (address_delta)

def copyPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => copyIteration (copyPrefix s n)

def copyDone (s : Cpu) (total : Nat) := copyTested (copyPrefix s total)

structure CopyInput (s : Cpu) (total : Nat) : Prop where
  fits : total ≤ 127
  live : s.ms = none
  count : s.regs.get .rcx = BitVec.ofNat 64 total
  code : canonical s.rip = true
  exit : canonical (s.rip + 22#64) = true
  apart : ∀ i : Fin total, total ≤ (s.regs.get .rbp + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat

structure CopyPrefixView (s out : Cpu) (total n : Nat) : Prop where
  source : out.regs.get .rbp = s.regs.get .rbp + BitVec.ofNat 64 n
  dest : out.regs.get .rdi = s.regs.get .rdi + BitVec.ofNat 64 n
  left : out.regs.get .rcx = BitVec.ofNat 64 total - BitVec.ofNat 64 n
  stack : out.regs.get .rsp = s.regs.get .rsp
  live : out.ms = none
  pc : out.rip = s.rip
  preserved : ∀ p, n ≤ (p - s.regs.get .rdi).toNat → out.mem.read p = s.mem.read p
  copied : ∀ j < n, out.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j) =
    s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 j)

private theorem offset_exact (a : Val) (n : Nat) (small : n < 2 ^ 64) :
    (a + BitVec.ofNat 64 n - a).toNat = n := by
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem copyPrefix_effect (s : Cpu) (total : Nat) (ready : CopyInput s total) (n : Nat) (limit : n ≤ total) :
    CopyPrefixView s (copyPrefix s n) total n := by
  induction n with
  | zero =>
    refine ⟨by simp [copyPrefix], by simp [copyPrefix], ?_, rfl, ready.live, rfl, fun _ _ => rfl, ?_⟩
    · simpa [copyPrefix] using ready.count
    · omega
  | succ n ih =>
    let mid := copyPrefix s n
    let out := copyIteration mid
    have before := ih (by omega)
    have more : mid.regs.get .rcx ≠ 0#64 := by
      rw [show mid.regs.get .rcx = _ from before.left]
      intro zero
      have equal : BitVec.ofNat 64 total = BitVec.ofNat 64 n := by
        rw [← BitVec.sub_add_cancel (BitVec.ofNat 64 total) (BitVec.ofNat 64 n), zero, BitVec.zero_add]
      have sizes := congrArg BitVec.toNat equal
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := ready.fits; omega : total < 2 ^ 64),
        Nat.mod_eq_of_lt (by have := ready.fits; omega : n < 2 ^ 64)] at sizes
      omega
    have body := copyIteration_effect mid before.live more (by rw [show mid.rip = _ from before.pc]; exact ready.code)
      (by rw [show mid.rip = _ from before.pc]; exact ready.exit)
    have mem : out.mem = mid.mem.write (s.regs.get .rdi + BitVec.ofNat 64 n) (s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 n)) := by
      rw [show out.mem = _ from body.memory, show mid.regs.get .rdi = _ from before.dest,
        show mid.regs.get .rbp = _ from before.source]
      have source : mid.mem.read (s.regs.get .rbp + BitVec.ofNat 64 n) =
          s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 n) :=
        before.preserved _ ((show n ≤ total by omega).trans (ready.apart ⟨n, by omega⟩))
      simp [Mem.writeSize, Size.bytes, Mem.writeN, Mem.readSize, Mem.readN, source]
    have update (p : Val) (h : n < (p - s.regs.get .rdi).toNat) : p ≠ s.regs.get .rdi + BitVec.ofNat 64 n := by
      intro same
      rw [same, offset_exact _ n (by have := ready.fits; omega)] at h
      omega
    have bump (a : Val) : a + BitVec.ofNat 64 n + 1#64 = a + BitVec.ofNat 64 (n + 1) := by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have left : (BitVec.ofNat 64 total - BitVec.ofNat 64 n) - 1#64 = BitVec.ofNat 64 total - BitVec.ofNat 64 (n + 1) := by
      rw [BitVec.ofNat_add, ← BitVec.sub_sub]
    change CopyPrefixView s out total (n + 1)
    refine ⟨body.source.trans ((congrArg (· + 1#64) before.source).trans (bump _)),
      body.target.trans ((congrArg (· + 1#64) before.dest).trans (bump _)),
      body.left.trans ((congrArg (· - 1#64) before.left).trans left),
      body.stack.trans before.stack, body.live, body.pc.trans before.pc, ?_, ?_⟩
    · intro p outside
      rw [mem, Mem.read_write_ne _ _ _ _ (update p (by omega)), before.preserved p (by omega)]
    · intro j inside
      by_cases last : j = n
      · subst j
        rw [mem, Mem.read_write_same]
      · have distinct : s.regs.get .rdi + BitVec.ofNat 64 j ≠ s.regs.get .rdi + BitVec.ofNat 64 n := by
          intro eq
          have same := congrArg (fun p => (p - s.regs.get .rdi).toNat) eq
          dsimp only at same
          rw [offset_exact _ j (by have := ready.fits; omega), offset_exact _ n (by have := ready.fits; omega)] at same
          exact last same
        rw [mem, Mem.read_write_ne _ _ _ _ distinct, before.copied j (by omega)]

theorem copyDone_bytes (s : Cpu) (total : Nat) (ready : CopyInput s total) :
    (copyDone s total).rip = s.rip + 22#64 ∧
    (∀ i : Fin total, (copyDone s total).mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) =
      s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 i.val)) := by
  let mid := copyPrefix s total
  have copied := copyPrefix_effect s total ready total (by omega)
  have test := copyTest_effect mid copied.live (by rw [show mid.rip = _ from copied.pc]; exact ready.exit)
  have empty : mid.regs.get .rcx = 0#64 := by rw [show mid.regs.get .rcx = _ from copied.left, BitVec.sub_self]
  refine ⟨?_, fun i => ?_⟩
  · rw [show (copyDone s total).rip = _ from test.pc, show mid.rip = _ from copied.pc, if_pos empty]
  · rw [show (copyDone s total).mem = _ from test.memory]
    exact copied.copied i.val i.isLt

end Crypto.SHA512OneShot.X86_64
