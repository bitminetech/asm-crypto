import Proofs.SHA512Update.X86Refill
import Proofs.SHA512Block.X86SeedUpdateCopy
import Proofs.SHA512Block.X86SeedCopyPublicTrace

namespace Crypto.SHA512Update.X86_64
open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.ChaCha20.X86_64 (below)
open Crypto.SHA512CallerRebindImage.X86_64 (update)

def unalignedLoad : Instr := ⟨.movx .zero .d .b .rax (.mem {base := some .rbp, index := some .rcx}), 5⟩
def unalignedStore : Instr := ⟨.mov .b (.mem {base := some .rdi, index := some .rcx}) (.reg .rax), 3⟩
def unalignedInc : Instr := ⟨.un .inc .q (.reg .rcx), 3⟩
def unalignedCmp : Instr := ⟨.bin .cmp .q (.reg .rcx) (.imm 128#64), 7⟩
def unalignedBranch : Instr := ⟨.jcc .b (-20#64), 2⟩
def unalignedByte : List Instr :=
  [unalignedLoad, unalignedStore, unalignedInc, unalignedCmp, unalignedBranch]

set_option maxRecDepth 8192 in
theorem unaligned_checked : ((update.drop 77).take 5).mapM seedDecode = some unalignedByte := by decide +kernel

private theorem load_effect (s : Cpu) (live : s.ms = none) :
    step unalignedLoad s = {s with
      regs := s.regs.set .rax ((s.mem.read (s.regs.get .rbp + s.regs.get .rcx)).setWidth 64),
      rip := s.rip + 5#64} := by
  simp [unalignedLoad, step, Cpu.stopped, live, Cpu.readOperand, Cpu.readMem, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Scale.toVal, Mem.readSize, Size.bytes, Mem.readN, Value.zext, Value.writeView]
  have lift (v : BitVec 8) : Value.trunc .d (Value.trunc .b (v.setWidth 64)) = v.setWidth 64 := by
    simp [Value.trunc, Size.mask]
    revert v
    decide +kernel
  rw [lift]

private theorem store_effect (s : Cpu) (live : s.ms = none) :
    step unalignedStore s = {s with
      mem := s.mem.writeSize .b (s.regs.get .rdi + s.regs.get .rcx) (s.regs.get .rax),
      rip := s.rip + 3#64} := by
  simp [unalignedStore, step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg,
    Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Ea.addr, Ea.offset, Scale.toVal,
    Mem.writeSize, Size.bytes, Mem.writeN, Value.trunc, Size.mask]
  congr 1
  generalize (s.regs.get .rax).setWidth 8 = octet
  revert octet
  decide +kernel

private theorem bump (s : Cpu) (live : s.ms = none) :
    step unalignedInc s = {s with
      regs := s.regs.set .rcx (s.regs.get .rcx + 1#64),
      rip := s.rip + 3#64, flags := Flags.inc .q (s.regs.get .rcx) s.flags} := by
  simp [unalignedInc, step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setFlags, Cpu.writeOperand,
    Cpu.setReg, Cpu.setRip, Value.writeView, Flags.addResult]

private theorem compare (s : Cpu) (live : s.ms = none) :
    step unalignedCmp s = {s with
      rip := s.rip + 7#64, flags := Flags.sub .q (s.regs.get .rcx) 128#64 s.flags} := by
  simp [unalignedCmp, step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.setFlags,
    Cpu.setRip, wellFormed2, Operand.isMem, Value.trunc_q]

def unalignedIndex (s : Cpu) := s.regs.get .rcx + 1#64

def unalignedPC (s : Cpu) :=
  s.rip + (if (unalignedIndex s).toNat < 128 then 0#64 else 20#64)

structure UnalignedStep (s out : Cpu) : Prop where
  memory : out.mem = s.mem.writeSize .b (s.regs.get .rdi + s.regs.get .rcx)
    ((s.mem.read (s.regs.get .rbp + s.regs.get .rcx)).setWidth 64)
  index : out.regs.get .rcx = unalignedIndex s
  preserve : ∀ r, r ≠ .rax → r ≠ .rcx → out.regs.get r = s.regs.get r
  live : out.ms = none
  cursor : out.rip = unalignedPC s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem unaligned_byte_effect (s : Cpu) (live : s.ms = none) (canonicalBack : canonical s.rip = true) :
    UnalignedStep s (run unalignedByte s) := by
  let l := step unalignedLoad s
  let w := step unalignedStore l
  let i := step unalignedInc w
  let c := step unalignedCmp i
  have hL : l = _ := load_effect s live
  have hW : w = _ := store_effect l (by rw [hL]; exact live)
  have hI : i = _ := bump w (by rw [hW, hL]; exact live)
  have hC : c = _ := compare i (by rw [hI, hW, hL]; exact live)
  have lc : c.ms = none := by rw [hC, hI, hW, hL]; exact live
  have cp : c.rip = s.rip + 18#64 := by rw [hC, hI, hW, hL]; simp [BitVec.add_assoc]
  have ret : canonical (c.rip + 2#64 + (-20#64)) = true := by rw [cp]; simpa [BitVec.add_assoc] using canonicalBack
  change UnalignedStep s (step unalignedBranch c)
  unfold unalignedBranch
  rw [step_jcc _ _ lc (fun _ => ret)]
  rw [hC, hI, hW, hL]
  have dx := below (unalignedIndex s) 128#64 (Flags.inc .q (s.regs.get .rcx) s.flags)
  constructor
  · simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same]
  · simp (config := {decide := true}) [unalignedIndex, Regs.get_set_ne, Regs.get_set_same]
  · intro r a b
    simp [Regs.get_set_ne, Ne.symm a, Ne.symm b]
  · exact live
  · simp (config := {decide := true}) only [Cc.eval, unalignedPC, Regs.get_set_ne,
      Regs.get_set_same, BitVec.add_assoc, show (20#64 + -20#64) = 0#64 by decide,
      show (5#64 + (3#64 + (3#64 + (7#64 + 2#64)))) = 20#64 by decide, BitVec.add_zero]
    change (if (Flags.sub .q (unalignedIndex s) 128#64
      (Flags.inc .q (s.regs.get .rcx) s.flags)).cf = true then s.rip else s.rip + 20#64) = _
    rw [show (Flags.sub .q (unalignedIndex s) 128#64 (Flags.inc .q (s.regs.get .rcx) s.flags)).cf = _ from dx]
    by_cases smaller : (unalignedIndex s).toNat < 128 <;> simp [smaller]

def unalignedPrefix (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => run unalignedByte (unalignedPrefix s n)

structure UnalignedCopy (s out : Cpu) (n : Nat) : Prop where
  index : out.regs.get .rcx = BitVec.ofNat 64 n
  cursor : out.rip = s.rip + (if n = 128 then 20#64 else 0#64)
  preserve : ∀ r, r ≠ .rax → r ≠ .rcx → out.regs.get r = s.regs.get r
  live : out.ms = none
  outside : ∀ p, n ≤ (p - s.regs.get .rdi).toNat → out.mem.read p = s.mem.read p
  copied : ∀ i < n, out.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i) =
    s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 i)

open Crypto.ARM64.Imported (address_delta byte128_address_inj)

theorem unaligned_prefix_effect (s : Cpu) (index : s.regs.get .rcx = 0#64)
    (live : s.ms = none) (back : canonical s.rip = true)
    (disjoint : ∀ i < 128, 128 ≤ (s.regs.get .rbp + BitVec.ofNat 64 i - s.regs.get .rdi).toNat)
    (n : Nat) (bound : n ≤ 128) : UnalignedCopy s (unalignedPrefix s n) n := by
  induction n with
  | zero =>
    exact ⟨index, by simp [unalignedPrefix], fun _ _ _ => rfl, live, fun _ _ => rfl, fun _ h => by omega⟩
  | succ n ih =>
    let mid := unalignedPrefix s n
    have prev := ih (by omega)
    have pc : mid.rip = s.rip := by
      simpa only [if_neg (by omega : n ≠ 128), BitVec.add_zero] using prev.cursor
    have step := unaligned_byte_effect mid prev.live (pc ▸ back)
    have src := prev.preserve .rbp (by decide) (by decide)
    have dst := prev.preserve .rdi (by decide) (by decide)
    have next : unalignedIndex mid = BitVec.ofNat 64 (n + 1) := by
      rw [unalignedIndex, prev.index, BitVec.ofNat_add]
    have nextNat : (unalignedIndex mid).toNat = n + 1 := by
      rw [next, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have mem : (run unalignedByte mid).mem =
        mid.mem.write (s.regs.get .rdi + BitVec.ofNat 64 n) (s.mem.read (s.regs.get .rbp + BitVec.ofNat 64 n)) := by
      rw [step.memory, dst, src, prev.index]
      have source : mid.mem.read (s.regs.get .rbp + BitVec.ofNat 64 n) = _ :=
        prev.outside _ ((by omega : n ≤ 128).trans (disjoint n (by omega)))
      simp [Mem.writeSize, Size.bytes, Mem.writeN, source]
    change UnalignedCopy s (run unalignedByte mid) (n + 1)
    refine ⟨step.index.trans next, ?_, fun r a b => (step.preserve r a b).trans (prev.preserve r a b),
      step.live, ?_, ?_⟩
    · rw [step.cursor, unalignedPC, pc, nextNat]
      by_cases last : n + 1 = 128 <;> simp [last, show n + 1 < 128 ↔ n + 1 ≠ 128 by omega]
    · intro p outside
      have apart : p ≠ s.regs.get .rdi + BitVec.ofNat 64 n := by
        intro same
        rw [same, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at outside
        omega
      rw [mem, Mem.read_write_ne _ _ _ _ apart, prev.outside p (by omega)]
    · intro i hi
      by_cases last : i = n
      · subst i
        rw [mem, Mem.read_write_same]
      · have apart : s.regs.get .rdi + BitVec.ofNat 64 i ≠ s.regs.get .rdi + BitVec.ofNat 64 n :=
          fun equal => last ((byte128_address_inj (s.regs.get .rdi) ⟨i, by omega⟩ ⟨n, by omega⟩).mp equal)
        rw [mem, Mem.read_write_ne _ _ _ _ apart, prev.copied i (by omega)]


open Crypto.X86_64 (Event)
open Crypto.BlsFpNeg.X86_64 (localAccesses)

def indexedCopyEvents (pc source dest cursor : Val) : List Event :=
  [(pc, unalignedLoad, [⟨false, source + cursor, 1⟩]),
    (pc + 5#64, unalignedStore, [⟨true, dest + cursor, 1⟩]),
    (pc + 8#64, unalignedInc, []),
    (pc + 11#64, unalignedCmp, []),
    (pc + 18#64, unalignedBranch, [])]

set_option maxRecDepth 8192 in
theorem unaligned_byte_events (s : Cpu) (live : s.ms = none) :
    blockObservation unalignedByte s =
      indexedCopyEvents s.rip (s.regs.get .rbp) (s.regs.get .rdi) (s.regs.get .rcx) := by
  let l := step unalignedLoad s
  let w := step unalignedStore l
  let i := step unalignedInc w
  let c := step unalignedCmp i
  have hL : l = _ := load_effect s live
  have hW : w = _ := store_effect l (by rw [hL]; exact live)
  have hI : i = _ := bump w (by rw [hW, hL]; exact live)
  have hC : c = _ := compare i (by rw [hI, hW, hL]; exact live)
  change [(s.rip, _, _), (l.rip, _, _), (w.rip, _, _), (i.rip, _, _), (c.rip, _, _)] = _
  rw [hC, hI, hW, hL]
  simp (config := {decide := true}) [indexedCopyEvents, unalignedLoad, unalignedStore, unalignedInc,
    unalignedCmp, unalignedBranch, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset, Scale.toVal, BitVec.add_assoc]
  change l.regs.get .rdi + l.regs.get .rcx = _
  rw [hL]
  simp (config := {decide := true}) [Regs.get_set_ne]


open Crypto.SHA512Blocks.X86_64.Caller (RepairedUpdateAccess)

structure UnalignedEntrance (s : Cpu) : Prop where
  index : s.regs.get .rcx = 0#64
  live : s.ms = none
  back : canonical s.rip = true
  disjoint : ∀ i < 128, 128 ≤ (s.regs.get .rbp + BitVec.ofNat 64 i - s.regs.get .rdi).toNat

structure UnalignedPublic (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  source : s.regs.get .rbp = t.regs.get .rbp
  dest : s.regs.get .rdi = t.regs.get .rdi

set_option maxRecDepth 8192 in
theorem unaligned_prefix_matched {base a b s t}
    (ps : ∀ i < 128, RepairedUpdateAccess base a (unalignedPrefix s i) unalignedByte)
    (pt : ∀ i < 128, RepairedUpdateAccess base b (unalignedPrefix t i) unalignedByte)
    (readyS : UnalignedEntrance s) (readyT : UnalignedEntrance t) (same : UnalignedPublic s t)
    (n : Nat) (bound : n ≤ 128) :
    ∃ code events, MachineSeedReplay seedDecode update base a s code events (unalignedPrefix s n) ∧
      MachineSeedReplay seedDecode update base b t code events (unalignedPrefix t n) ∧ events.length ≤ 16 * n := by
  induction n with
  | zero => exact ⟨[], [], .nil _, .nil _, by simp⟩
  | succ i ih =>
    obtain ⟨_, _, pastS, pastT, cost⟩ := ih (by omega)
    let u := unalignedPrefix s i
    let v := unalignedPrefix t i
    have U := unaligned_prefix_effect s readyS.index readyS.live readyS.back readyS.disjoint i (by omega)
    have V := unaligned_prefix_effect t readyT.index readyT.live readyT.back readyT.disjoint i (by omega)
    have obs : blockObservation unalignedByte u = blockObservation unalignedByte v := by
      rw [unaligned_byte_events u U.live, unaligned_byte_events v V.live, U.cursor, V.cursor, same.pc,
        U.preserve .rbp (by decide) (by decide), V.preserve .rbp (by decide) (by decide), same.source,
        U.preserve .rdi (by decide) (by decide), V.preserve .rdi (by decide) (by decide), same.dest,
        U.index, V.index]
    have runS := seedReplay_observed (ps i (by omega))
    have runT := obs.symm ▸ seedReplay_observed (pt i (by omega))
    refine ⟨_, _, seedReplay_append pastS runS, seedReplay_append pastT runT, ?_⟩
    simp only [List.length_append]
    have : (blockObservation unalignedByte (unalignedPrefix s i)).length ≤ 16 := by
      rw [unaligned_byte_events u U.live]
      change 5 ≤ 16
      decide +kernel
    omega

end Crypto.SHA512Update.X86_64
