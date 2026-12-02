import Proofs.AES128CTR.X86EncryptControl

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ARM64.Imported (region_store_delta)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.Keccak256 (byteLength)
open Crypto.X86_64 (read64_write64)

def encryptFirstKeyXor : Instr := { mixXorIndexed .rbp .rax with len := 5 }
def encryptFirstKeyBody : List Instr := [mixReadIndexed .rax .rbx, encryptFirstKeyXor]
def encryptFirstKeyCycle : List Instr := encryptFirstKeyBody ++ mixLatch (-16#64) 2

theorem encrypt_first_key_bound :
    encrypt4Instructions[12]?.bind decodeChunk = some mixResetIndex ∧
    byteLength (encrypt4Instructions.take 13) = 0x20 ∧
    ((encrypt4Instructions.drop 13).take 5).mapM decodeChunk = some encryptFirstKeyCycle := by
  decide +kernel

private theorem encrypt_first_xor_effect (s : Cpu) (live : s.ms = none) :
    let out := step encryptFirstKeyXor s
    out.mem = s.mem.writeSize .q (mixIndexedAddress s .rbp)
      (s.mem.readSize .q (mixIndexedAddress s .rbp) ^^^ s.regs.get .rax) ∧
    out.regs = s.regs ∧ out.ms = none ∧ out.rip = s.rip + 5#64 := by
  have opcode : encryptFirstKeyXor =
    ⟨.bin .xor .q (.mem {base := some .rbp, index := some .rcx, scale := .s8}) (.reg .rax), 5⟩ := rfl
  dsimp only
  rw [opcode]
  simp [mixIndexedAddress, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.readMem, Cpu.writeMem, Ea.addr, Ea.offset, Scale.toVal,
    Cpu.setFlags, Cpu.setRip, Value.trunc_q, Cpu.undefBit]

def encryptFirstKeyMemory (s : Cpu) : Mem :=
  let address := mixIndexedAddress s .rbp
  s.mem.writeSize .q address (s.mem.readSize .q address ^^^ s.mem.readSize .q (mixIndexedAddress s .rbx))

theorem encrypt_first_key_body_effect (s : Cpu) (live : s.ms = none) :
    let out := execute encryptFirstKeyBody s
    out.mem = encryptFirstKeyMemory s ∧ out.ms = none ∧ out.rip = s.rip + 9#64 ∧
    (∀ r, r ≠ .rax → out.regs.get r = s.regs.get r) := by
  let loaded := step (mixReadIndexed .rax .rbx) s
  have load : loaded = _ := mix_read_indexed_effect s .rax .rbx live
  have active : loaded.ms = none := by rw [load]; exact live
  have memory : loaded.mem = s.mem := by rw [load]
  have cursor : loaded.rip = s.rip + 4#64 := by rw [load]
  have regs (r : GPR) (keep : r ≠ .rax) : loaded.regs.get r = s.regs.get r := by
    rw [load]
    change (s.regs.set .rax _).get r = _
    exact Regs.get_set_ne _ _ _ _ keep.symm
  have word : loaded.regs.get .rax = s.mem.readSize .q (mixIndexedAddress s .rbx) := by
    rw [load]
    change (s.regs.set .rax _).get .rax = _
    exact Regs.get_set_same _ _ _
  have address : mixIndexedAddress loaded .rbp = mixIndexedAddress s .rbp := by
    simp only [mixIndexedAddress, regs .rbp (by decide), regs .rcx (by decide)]
  obtain ⟨mem, same, active, pc⟩ := encrypt_first_xor_effect loaded active
  have shape : execute encryptFirstKeyBody s = step encryptFirstKeyXor loaded := rfl
  dsimp only
  rw [shape]
  refine ⟨?_, active, ?_, fun r other => (congrArg (·.get r) same).trans (regs r other)⟩
  · rw [mem, memory, address, word]
    rfl
  · rw [pc, cursor, BitVec.add_assoc]
    rfl

private theorem encrypt_pc_add (base : Val) (offset width : Nat) :
    encryptPC base offset + BitVec.ofNat 64 width = encryptPC base (offset + width) := by
  simp only [encryptPC, BitVec.ofNat_add, BitVec.add_assoc]

theorem encrypt_first_key_cycle_effect (base : Val) (s : Cpu) (i : Fin 8) (live : s.ms = none)
    (pc : s.rip = encryptPC base 0x20) (index : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (target : canonical (encryptPC base 0x20) = true) :
    let out := execute encryptFirstKeyCycle s
    out.mem = encryptFirstKeyMemory s ∧ out.ms = none ∧ out.regs.get .rcx = BitVec.ofNat 64 (i.val + 1) ∧
    (∀ r, r ≠ .rax → r ≠ .rcx → out.regs.get r = s.regs.get r) ∧
    out.rip = encryptPC base (if i.val + 1 < 8 then 0x20 else 0x30) := by
  let ready := execute encryptFirstKeyBody s
  obtain ⟨memory, alive, cursor, regs⟩ := encrypt_first_key_body_effect s live
  have loop : canonical (ready.rip + (5#64 + BitVec.ofNat 64 2 + (-16#64))) = true := by
    rw [cursor, pc, BitVec.add_assoc, show 9#64 + (5#64 + BitVec.ofNat 64 2 + (-16#64)) = 0#64 from rfl, BitVec.add_zero]
    exact target
  obtain ⟨count, mem, running, next⟩ := mix_latch_effect ready i (-16#64) 2 alive ((regs .rcx (by decide)).trans index) loop
  have split : execute encryptFirstKeyCycle s = execute (mixLatch (-16#64) 2) ready := by
    simp only [encryptFirstKeyCycle, execute, List.foldl_append, ready]
  dsimp only
  rw [split]
  refine ⟨mem.trans memory, running, ?_, ?_, ?_⟩
  · rw [count]
    exact Regs.get_set_same _ _ _
  · intro r other counter
    rw [count, Regs.get_set_ne _ _ _ _ counter.symm]
    exact regs r other
  · rw [next, cursor, pc]
    by_cases more : i.val + 1 < 8
    · rw [if_pos more, if_pos more, BitVec.add_assoc,
        show 9#64 + (5#64 + BitVec.ofNat 64 2 + (-16#64)) = 0#64 from rfl, BitVec.add_zero]
    · rw [if_neg more, if_neg more, BitVec.add_assoc]
      exact encrypt_pc_add base 0x20 16

def FirstKeySeparation (s : Cpu) : Prop :=
  ∀ i j k : Fin 8, 8 ≤ (laneAddress (s.regs.get .rbx) i + BitVec.ofNat 64 k.val - laneAddress (s.regs.get .rbp) j).toNat

private theorem first_key_writes (s out : Cpu) (i : Fin 8) (index : s.regs.get .rcx = BitVec.ofNat 64 i.val)
    (mem : out.mem = encryptFirstKeyMemory s) (blocks : out.regs.get .rbp = s.regs.get .rbp)
    (schedule : out.regs.get .rbx = s.regs.get .rbx) (apart : FirstKeySeparation s) :
    readMixPlanes out .rbx = readMixPlanes s .rbx ∧
    (∀ j, readMixPlanes out .rbp j = if j = i then readMixPlanes s .rbp j ^^^ readMixPlanes s .rbx j else readMixPlanes s .rbp j) ∧
    (∀ p, 64 ≤ (p - s.regs.get .rbp).toNat → out.mem.read p = s.mem.read p) := by
  have formula : out.mem = s.mem.writeSize .q (laneAddress (s.regs.get .rbp) i)
      (readMixPlanes s .rbp i ^^^ readMixPlanes s .rbx i) := by
    rw [mem]
    unfold encryptFirstKeyMemory readMixPlanes
    rw [indexed_lane_address s .rbp i index, indexed_lane_address s .rbx i index]
  refine ⟨?_, ?_, ?_⟩
  · funext j
    unfold readMixPlanes
    rw [formula, schedule]
    exact read_word_outside_store _ _ _ _ (apart j i)
  · intro j
    unfold readMixPlanes
    rw [formula, blocks]
    by_cases same : j = i
    · subst j
      rw [if_pos rfl, read64_write64]
      rfl
    · rw [if_neg same, read_other_plane _ _ _ _ _ same]
  · intro p outside
    rw [formula]
    have inside := i.isLt
    exact store64_outside _ _ _ _ (region_store_delta _ _ _ _ _ (by omega) outside)

def runFirstKey (s : Cpu) : Nat → Cpu
  | 0 => s
  | n + 1 => execute encryptFirstKeyCycle (runFirstKey s n)

structure FirstKeyProgress (base : Val) (s out : Cpu) (n : Nat) : Prop where
  pc : out.rip = encryptPC base (if n < 8 then 0x20 else 0x30)
  live : out.ms = none
  index : out.regs.get .rcx = BitVec.ofNat 64 n
  regs : ∀ r, r ≠ .rax → r ≠ .rcx → out.regs.get r = s.regs.get r
  schedule : readMixPlanes out .rbx = readMixPlanes s .rbx
  data : ∀ i : Fin 8, readMixPlanes out .rbp i =
    if i.val < n then readMixPlanes s .rbp i ^^^ readMixPlanes s .rbx i else readMixPlanes s .rbp i
  frame : ∀ p, 64 ≤ (p - s.regs.get .rbp).toNat → out.mem.read p = s.mem.read p

set_option maxRecDepth 8192 in
theorem first_key_progress (base : Val) (s : Cpu) (n : Nat) (bound : n ≤ 8) (live : s.ms = none)
    (pc : s.rip = encryptPC base 0x20) (count : s.regs.get .rcx = 0#64)
    (branch : canonical (encryptPC base 0x20) = true) (apart : FirstKeySeparation s) :
    FirstKeyProgress base s (runFirstKey s n) n := by
  induction n with
  | zero => exact ⟨pc, live, count, fun _ _ _ => rfl, rfl, fun _ => by simp [runFirstKey], fun _ _ => rfl⟩
  | succ n ih =>
    let before := runFirstKey s n
    let i : Fin 8 := ⟨n, by omega⟩
    have old := ih (by omega)
    have atLoop : before.rip = encryptPC base 0x20 := by simpa only [if_pos (show n < 8 by omega)] using old.pc
    have separate : FirstKeySeparation before := by
      unfold FirstKeySeparation
      rw [old.regs .rbx (by decide) (by decide), old.regs .rbp (by decide) (by decide)]
      exact apart
    obtain ⟨mem, active, index, regs, cursor⟩ := encrypt_first_key_cycle_effect base before i old.live atLoop old.index branch
    obtain ⟨keys, data, frame⟩ := first_key_writes before (execute encryptFirstKeyCycle before) i old.index mem
      (regs .rbp (by decide) (by decide)) (regs .rbx (by decide) (by decide)) separate
    refine ⟨cursor, active, index, fun r a c => (regs r a c).trans (old.regs r a c), keys.trans old.schedule, ?_, ?_⟩
    · intro j
      change readMixPlanes (execute encryptFirstKeyCycle before) .rbp j = _
      rw [data, old.schedule, old.data j]
      by_cases current : j = i
      · subst j
        rw [if_pos rfl, if_neg (Nat.lt_irrefl n), if_pos (show i.val < n + 1 by exact Nat.lt_succ_self n)]
      · have other : j.val ≠ n := fun eq => current (Fin.ext eq)
        rw [if_neg current]
        by_cases priorLane : j.val < n
        · rw [if_pos priorLane, if_pos (show j.val < n + 1 by omega)]
        · rw [if_neg priorLane, if_neg (show ¬j.val < n + 1 by omega)]
    · intro p outside
      have away : 64 ≤ (p - before.regs.get .rbp).toNat := by rwa [old.regs .rbp (by decide) (by decide)]
      exact (frame p away).trans (old.frame p outside)

end Crypto.AES128CTR.X86_64
