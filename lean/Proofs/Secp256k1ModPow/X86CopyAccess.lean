import Proofs.Secp256k1ModPow.X86ControlGrants
import Proofs.Poly1305.X86AeadMacArgs

namespace Crypto.Secp256k1.ModPow.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Poly1305.X86_64 (DataGrants data_grants_append localAccesses loadWord saveWord
  load_word_effect load_word_accesses save_word_effect save_word_accesses execute_append)
open Crypto.X25519.Invert.X86_64 (copyPrefix transfer transfer_effect)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)

private theorem store_access (s : Cpu) (dst : GPR) (off : Val) (width : Nat) :
    localAccesses s (saveWord dst off .rax width) =
      some [⟨true, s.regs.get dst + off, 8⟩] :=
  save_word_accesses s dst off .rax width

theorem empty_grant {a : Authority} {s : Cpu} {op : Instr}
    (seen : localAccesses s op = some []) :
    ∃ events, localAccesses s op = some events ∧ ∀ x ∈ events, DataPermitted a x :=
  ⟨[], seen, by simp⟩

private theorem only_grant {a : Authority} {s : Cpu} {op : Instr} {access : DataAccess}
    (seen : localAccesses s op = some [access]) (allowed : DataPermitted a access) :
    ∃ events, localAccesses s op = some events ∧ ∀ x ∈ events, DataPermitted a x :=
  ⟨[access], seen, fun _ found => (List.mem_singleton.mp found).symm ▸ allowed⟩

theorem transfer_grants {a : Authority} (s : Cpu) (src dst : GPR) (fromOff toOff loads stores : Nat)
    (live : s.ms = none) (dstKept : dst ≠ .rax)
    (read : DataPermitted a ⟨false, s.regs.get src + BitVec.ofNat 64 fromOff, 8⟩)
    (write : DataPermitted a ⟨true, s.regs.get dst + BitVec.ofNat 64 toOff, 8⟩) :
    DataGrants a (transfer src dst fromOff toOff loads stores) s := by
  let first := loadWord .rax src (BitVec.ofNat 64 fromOff) loads
  let last := saveWord dst (BitVec.ofNat 64 toOff) .rax stores
  have kept : (step first s).regs.get dst = s.regs.get dst := by
    rw [show step first s = _ from load_word_effect s .rax src _ loads live]
    exact Regs.get_set_ne _ _ _ _ dstKept.symm
  have firstSeen : localAccesses s first = some [⟨false, s.regs.get src + BitVec.ofNat 64 fromOff, 8⟩] :=
    load_word_accesses s .rax src _ loads
  have lastSeen : localAccesses (step first s) last = some [⟨true, s.regs.get dst + BitVec.ofNat 64 toOff, 8⟩] :=
    (store_access _ _ _ _).trans (congrArg (fun p => some [DataAccess.mk true (p + BitVec.ofNat 64 toOff) 8]) kept)
  exact ⟨only_grant firstSeen read, only_grant lastSeen write, trivial⟩

structure CopyAccess {a : Authority} (s : Cpu) (src dst : GPR) (fromOff toOff n : Nat) : Prop where
  read : ∀ i < n, DataPermitted a ⟨false, s.regs.get src + BitVec.ofNat 64 (fromOff + 8 * i), 8⟩
  write : ∀ i < n, DataPermitted a ⟨true, s.regs.get dst + BitVec.ofNat 64 (toOff + 8 * i), 8⟩

structure CopyControl (s out : Cpu) (pcOffset : Val) : Prop where
  live : out.ms = none
  pc : out.rip = s.rip + pcOffset
  regs : ∀ r, r ≠ .rax → out.regs.get r = s.regs.get r

private theorem transfer_control (s : Cpu) (src dst : GPR) (fromOff toOff r w : Nat) (live : s.ms = none)
    (dstKept : dst ≠ .rax) :
    CopyControl s (execute (transfer src dst fromOff toOff r w) s) (BitVec.ofNat 64 (r + w)) := by
  have effect := transfer_effect s src dst fromOff toOff r w live dstKept
  let first := loadWord .rax src (BitVec.ofNat 64 fromOff) r
  let last := saveWord dst (BitVec.ofNat 64 toOff) .rax w
  have started := load_word_effect s .rax src (BitVec.ofNat 64 fromOff) r live
  have after : (step first s).ms = none := (congrArg Cpu.ms started).trans live
  have wrote := save_word_effect (step first s) dst (BitVec.ofNat 64 toOff) .rax w after
  refine ⟨effect.2.1, ?_, effect.2.2⟩
  change (step last (step first s)).rip = _
  rw [wrote]
  change (step first s).rip + BitVec.ofNat 64 w = _
  rw [started, BitVec.add_assoc, BitVec.ofNat_add]

def copyWidth (loads stores : Nat → Nat) : Nat → Val
  | 0 => 0
  | n + 1 => copyWidth loads stores n + BitVec.ofNat 64 (loads n + stores n)

theorem copy_control (s : Cpu) (src dst : GPR) (fromOff toOff : Nat) (loads stores : Nat → Nat)
    (n : Nat) (live : s.ms = none) (dstKept : dst ≠ .rax) :
    CopyControl s (execute (copyPrefix src dst fromOff toOff loads stores n) s) (copyWidth loads stores n) := by
  induction n with
  | zero => exact ⟨live, (BitVec.add_zero s.rip).symm, fun _ _ => rfl⟩
  | succ n ih =>
    let before := execute (copyPrefix src dst fromOff toOff loads stores n) s
    have done := transfer_control before src dst (fromOff + 8 * n) (toOff + 8 * n) (loads n) (stores n) ih.live dstKept
    simp only [copyPrefix, Crypto.X25519.Invert.X86_64.copyPrefixWith, execute_append, copyWidth]
    refine ⟨done.live, ?_, fun r h => (done.regs r h).trans (ih.regs r h)⟩
    rw [done.pc, ih.pc, BitVec.add_assoc]

theorem copy_grants {a : Authority} (s : Cpu) (src dst : GPR) (fromOff toOff : Nat) (loads stores : Nat → Nat)
    (n : Nat) (live : s.ms = none) (srcKept : src ≠ .rax) (dstKept : dst ≠ .rax)
    (rights : CopyAccess (a := a) s src dst fromOff toOff n) :
    DataGrants a (copyPrefix src dst fromOff toOff loads stores n) s := by
  induction n with
  | zero => exact trivial
  | succ n ih =>
    let prior := copyPrefix src dst fromOff toOff loads stores n
    let before := execute prior s
    have unchanged := copy_control s src dst fromOff toOff loads stores n live dstKept
    rw [copyPrefix, Crypto.X25519.Invert.X86_64.copyPrefixWith, data_grants_append]
    refine ⟨ih ⟨fun i hit => rights.read i (by omega), fun i hit => rights.write i (by omega)⟩, ?_⟩
    refine transfer_grants before src dst _ _ _ _ unchanged.live dstKept ?_ ?_
    · rw [unchanged.regs src srcKept]
      exact rights.read n (Nat.lt_succ_self _)
    · rw [unchanged.regs dst dstKept]
      exact rights.write n (Nat.lt_succ_self _)

private theorem transfer_public {s t : Cpu} (src dst : GPR) (fromOff toOff r w : Nat) (dstKept : dst ≠ .rax)
    (live : s.ms = none) (live' : t.ms = none)
    (pc : s.rip = t.rip) (source : s.regs.get src = t.regs.get src) (target : s.regs.get dst = t.regs.get dst) :
    publicEvents (transfer src dst fromOff toOff r w) s = publicEvents (transfer src dst fromOff toOff r w) t := by
  let first := loadWord .rax src (BitVec.ofNat 64 fromOff) r
  let last := saveWord dst (BitVec.ofNat 64 toOff) .rax w
  have later (u : Cpu) (awake : u.ms = none) : (step first u).rip = u.rip + BitVec.ofNat 64 r ∧
      (step first u).regs.get dst = u.regs.get dst := by
    rw [show step first u = _ from load_word_effect u .rax src _ r awake]
    exact ⟨rfl, Regs.get_set_ne _ _ _ _ dstKept.symm⟩
  obtain ⟨sPC, sDst⟩ := later s live
  obtain ⟨tPC, tDst⟩ := later t live'
  change (s.rip, first, (localAccesses s first).getD []) ::
    [((step first s).rip, last, (localAccesses (step first s) last).getD [])] =
    (t.rip, first, (localAccesses t first).getD []) ::
    [((step first t).rip, last, (localAccesses (step first t) last).getD [])]
  rw [show localAccesses s first = _ from load_word_accesses s .rax src _ r,
    show localAccesses t first = _ from load_word_accesses t .rax src _ r,
    show localAccesses (step first s) last = _ from store_access _ _ _ _,
    show localAccesses (step first t) last = _ from store_access _ _ _ _,
    sPC, tPC, sDst, tDst, pc, source, target]

theorem copy_public {s t : Cpu} (src dst : GPR) (fromOff toOff : Nat) (loads stores : Nat → Nat)
    (n : Nat) (live : s.ms = none) (live' : t.ms = none) (srcKept : src ≠ .rax) (dstKept : dst ≠ .rax)
    (pc : s.rip = t.rip) (source : s.regs.get src = t.regs.get src) (target : s.regs.get dst = t.regs.get dst) :
    publicEvents (copyPrefix src dst fromOff toOff loads stores n) s =
      publicEvents (copyPrefix src dst fromOff toOff loads stores n) t := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := copy_control s src dst fromOff toOff loads stores n live dstKept
    have b := copy_control t src dst fromOff toOff loads stores n live' dstKept
    rw [copyPrefix, Crypto.X25519.Invert.X86_64.copyPrefixWith, publicEvents_append, publicEvents_append, ih]
    rw [transfer_public src dst _ _ _ _ dstKept a.live b.live
      (a.pc.trans ((congrArg (fun p => p + copyWidth loads stores n) pc).trans b.pc.symm))
      ((a.regs src srcKept).trans (source.trans (b.regs src srcKept).symm))
      ((a.regs dst dstKept).trans (target.trans (b.regs dst dstKept).symm))]

end Crypto.Secp256k1.ModPow.X86_64
