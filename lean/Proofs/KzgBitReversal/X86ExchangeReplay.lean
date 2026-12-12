import Proofs.KzgBitReversal.X86StackGrants

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append loadWord saveWord)

structure WordPair (authority : Authority) (a b : Val) : Prop where
  readLeft : WordGrant authority false a
  readRight : WordGrant authority false b
  writeLeft : WordGrant authority true a
  writeRight : WordGrant authority true b

def GrantPairs (authority : Authority) (s : Cpu) (n : Nat) : Prop :=
  ∀ j < n, WordPair authority (s.regs.get .rsi + BitVec.ofNat 64 (8 * j))
    (s.regs.get .rdi + BitVec.ofNat 64 (8 * j))

theorem load_access (s : Cpu) (dst src : GPR) (len : Nat) :
    localAccesses s (loadWord dst src 0 len) = some [⟨false, s.regs.get src, 8⟩] := by
  simp [localAccesses, bsr, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, loadWord, fromReg, Ea.addr, Ea.offset]

theorem store_access (s : Cpu) (dst src : GPR) (len : Nat) :
    localAccesses s (saveWord dst 0 src len) = some [⟨true, s.regs.get dst, 8⟩] := by
  simp [localAccesses, bsr, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, saveWord, fromReg, Ea.addr, Ea.offset]

theorem one_access (authority : Authority) (s : Cpu) (i : Instr) (writes : Bool) (address : Val)
    (observed : localAccesses s i = some [⟨writes, address, 8⟩]) (grant : WordGrant authority writes address) :
    InstructionGrants authority i s := by
  refine ⟨_, observed, ?_⟩
  intro a present
  obtain rfl := List.mem_singleton.mp present
  cases writes <;> exact access_grant authority _ address grant

theorem read_word_state (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (loadWord dst src 0 3) s = {s with
      regs := s.regs.set dst (s.mem.readSize .q (s.regs.get src)), rip := s.rip + 3#64} := by
  unfold loadWord
  rw [step_mov_reg_mem _ _ _ live rfl]
  simp [fromReg, Ea.addr, Ea.offset, Cpu.readMem, Value.writeView_q]

theorem write_word_state (s : Cpu) (dst src : GPR) (live : s.ms = none) :
    step (saveWord dst 0 src 3) s = {s with
      mem := s.mem.writeSize .q (s.regs.get dst) (s.regs.get src), rip := s.rip + 3#64} := by
  unfold saveWord
  rw [step_mov_mem_reg _ _ _ live rfl]
  simp [fromReg, Ea.addr, Ea.offset, Cpu.writeMem, Cpu.getReg, Value.trunc_q]

theorem transfer_grants (authority : Authority) (s : Cpu) (live : s.ms = none)
    (grant : WordPair authority (s.regs.get .rsi) (s.regs.get .rdi)) : DataGrants authority transferCode s := by
  change DataGrants authority [loadWord .rax .rsi 0 3, loadWord .rdx .rdi 0 3,
    saveWord .rsi 0 .rdx 3, saveWord .rdi 0 .rax 3] s
  refine ⟨one_access authority s _ false _ (load_access _ _ _ _) grant.readLeft, ?_⟩
  let first := step (loadWord .rax .rsi 0 3) s
  have one := read_word_state s .rax .rsi live
  have firstLive : first.ms = none := by rw [show first = _ from one]; exact live
  have right : first.regs.get .rdi = s.regs.get .rdi := by
    rw [show first = _ from one]
    simp (config := {decide := true}) [Regs.get_set_ne]
  change DataGrants authority [loadWord .rdx .rdi 0 3, saveWord .rsi 0 .rdx 3, saveWord .rdi 0 .rax 3] first
  refine ⟨one_access authority first _ false _ (load_access _ _ _ _) (by rw [right]; exact grant.readRight), ?_⟩
  let second := step (loadWord .rdx .rdi 0 3) first
  have two := read_word_state first .rdx .rdi firstLive
  have secondLive : second.ms = none := by rw [show second = _ from two]; exact firstLive
  have leftAddr : second.regs.get .rsi = s.regs.get .rsi := by
    rw [show second = _ from two, show first = _ from one]
    simp (config := {decide := true}) [Regs.get_set_ne]
  change DataGrants authority [saveWord .rsi 0 .rdx 3, saveWord .rdi 0 .rax 3] second
  refine ⟨one_access authority second _ true _ (store_access _ _ _ _) (by rw [leftAddr]; exact grant.writeLeft), ?_⟩
  let third := step (saveWord .rsi 0 .rdx 3) second
  have three := write_word_state second .rsi .rdx secondLive
  have rightAddr : third.regs.get .rdi = s.regs.get .rdi := by
    rw [show third = _ from three, show second = _ from two, show first = _ from one]
    simp (config := {decide := true}) [Regs.get_set_ne]
  change DataGrants authority [saveWord .rdi 0 .rax 3] third
  exact ⟨one_access authority third _ true _ (store_access _ _ _ _) (by rw [rightAddr]; exact grant.writeRight), trivial⟩

theorem exchange_grants (authority : Authority) (s : Cpu) (live : s.ms = none)
    (grant : WordPair authority (s.regs.get .rsi) (s.regs.get .rdi)) : DataGrants authority exchange s := by
  rw [exchange_parts, grants_append, grants_append, execute_append]
  exact ⟨⟨transfer_grants authority s live grant, cursor_without_data _ _⟩, exchange_branch_without_data _ _⟩

private theorem sub_count (n : Nat) :
    BitVec.ofNat 64 (8 * (n + 1)) - 8#64 = BitVec.ofNat 64 (8 * n) := by
  rw [Nat.mul_succ, BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

private theorem next_address (p : Val) (j : Nat) :
    p + 8#64 + BitVec.ofNat 64 (8 * j) = p + BitVec.ofNat 64 (8 * (j + 1)) := by
  rw [Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, BitVec.add_comm (8#64)]

set_option maxRecDepth 8192 in
theorem exchange_replay {base : Val} {authority : Authority} (n : Nat) (s : Cpu)
    (location : s.rip = base + 101#64) (image : loaded x86Instructions base s)
    (entry : CodeGrants base authority) (legal : CodeCanonical base)
    (live : s.ms = none) (fits : 8 * n < 2 ^ 64)
    (count : s.regs.get .rcx = BitVec.ofNat 64 (8 * n)) (grants : GrantPairs authority s n) :
    ∃ events, Replay x86Instructions base authority s (exchangeCode n) events (execute (exchangeCode n) s) := by
  induction n generalizing s with
  | zero => exact ⟨[], .nil s⟩
  | succ n ih =>
    let next := execute exchange s
    have canonical : X86.canonical s.rip = true := by rw [location]; exact legal 101 (by decide)
    have one := exchange_effect s live canonical
    have firstGrant := grants 0 (by omega)
    change WordPair authority (s.regs.get .rsi + 0#64) (s.regs.get .rdi + 0#64) at firstGrant
    rw [BitVec.add_zero, BitVec.add_zero] at firstGrant
    obtain ⟨firstEvents, first⟩ := fragment_replay exchange_checked location image entry
      (exchange_grants authority s live firstGrant) one.live
    have nextImage := keeps_code first image entry
    by_cases last : n = 0
    · subst n
      simpa only [exchangeCode, List.append_nil] using (show ∃ events, Replay x86Instructions base authority s exchange events next from ⟨firstEvents, first⟩)
    · have no : s.regs.get .rcx ≠ 8#64 := by
        rw [count]
        exact mt (last_exchange n fits).mp last
      have nextPC : next.rip = base + 101#64 := by simpa only [if_neg no, BitVec.add_zero, location] using one.pc
      have nextCount : next.regs.get .rcx = BitVec.ofNat 64 (8 * n) := by
        rw [one.registers, Regs.get_set_same, count, sub_count]
      have nextGrants : GrantPairs authority next n := by
        intro j inside
        have left : next.regs.get .rsi = s.regs.get .rsi + 8#64 := by
          rw [one.registers]
          simp (config := {decide := true}) [Regs.get_set_ne]
        have right : next.regs.get .rdi = s.regs.get .rdi + 8#64 := by
          rw [one.registers]
          simp (config := {decide := true}) [Regs.get_set_ne]
        rw [left, right, next_address, next_address]
        exact grants (j + 1) (by omega)
      obtain ⟨_, tail⟩ := ih next nextPC nextImage one.live (by omega) nextCount nextGrants
      rw [exchangeCode, execute_append]
      exact ⟨_, first.append tail⟩

end Crypto.KzgBitReversal.X86_64
