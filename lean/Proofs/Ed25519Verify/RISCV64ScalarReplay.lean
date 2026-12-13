import Proofs.Ed25519Verify.RISCV64ScalarGate

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline (BorrowScope)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.RISCV64.SailPort hiding scalar
open Crypto.Poly1305.RISCV64 (Op execute scalar dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open private unsigned_branch from Proofs.Ed25519Verify.RISCV64ScalarGate

def firstCompare (i : Fin 4) := wordLoad i ++ [lessEdge i]

def orderTaps (i : Fin 4) (s : CPU) : List Access :=
  [.read (s.reg 18 + BitVec.ofNat 64 (32 + 8 * i.val)) .double,
    .read (s.reg 28 + BitVec.ofNat 64 (8 * i.val)) .double]

theorem firstCompare_data (i : Fin 4) (s : CPU) :
    dataEvents (firstCompare i) s = orderTaps i s := by
  simp (config := {decide := true}) [firstCompare, wordLoad, lessEdge, orderTaps, dataEvents, scalar,
    Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem orderSetup_replay {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText image base extent s) (pc : s.pc = base + 78#64)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode orderSetup s) (orderSetupState s) := by
  apply segment (start := 24) (count := 2) orderSetup text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · intro e seen
    have empty : dataEvents orderSetup s = [] := rfl
    rw [empty] at seen
    contradiction

theorem textOfMemory {base : Addr} {s t : CPU} (loaded : CallerText image base extent s)
    (equal : t.mem = s.mem) : CallerText image base extent t :=
  ⟨by simpa only [Crypto.Poly1305.RISCV64.loaded, equal] using loaded.loaded,
    loaded.ram, equal.symm ▸ loaded.exec, loaded.length⟩

theorem even_add {a : Addr} (even : a.toNat % 2 = 0) (count : Nat) (half : count % 2 = 0) :
    (a + BitVec.ofNat 64 count).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  change (a.toNat + count % (2^64)) % (2^64) % 2 = 0
  omega

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
theorem word_replay {scope : BorrowScope} {base : Addr} {s : CPU} (i : Fin 4)
    (text : CallerText image base extent s) (pc : s.pc = base + BitVec.ofNat 64 (scalarWordSite i))
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem)
    (grants : ∀ a ∈ orderTaps i s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    ∃ events, BorrowedSailTrace scope.protected s events (wordCheck i s) ∧
      events = observePolyCode (if (signatureWord s i).toNat < (orderWord s i).toNat
        then firstCompare i else firstCompare i ++ [greaterEdge i]) s := by
  have front : BorrowedSailTrace scope.protected s (observePolyCode (firstCompare i) s)
      (execute (firstCompare i) s) := by
    apply segment (start := scalarWordIndex i) (count := 3) (firstCompare i) text
    · have off : byteLength (leading (scalarWordIndex i)) = scalarWordSite i := by
        fin_cases i <;> decide +kernel
      rwa [off]
    · exact even
    · fin_cases i <;> decide +kernel
    · fin_cases i <;> unfold ChunkPacked <;> decide +kernel
    · fin_cases i <;> decide +kernel
    · fin_cases i <;> decide +kernel
    · fin_cases i <;> decide +kernel
    · exact permissions
    · simpa only [firstCompare_data] using grants
  let t := execute (wordLoad i) s
  let u := (lessEdge i).step t
  have first : execute (firstCompare i) s = u := by
    rw [firstCompare, Crypto.Poly1305.RISCV64.execute_append]
    rfl
  rw [first] at front
  by_cases smaller : (signatureWord s i).toNat < (orderWord s i).toNat
  · refine ⟨observePolyCode (firstCompare i) s, ?_, by simp only [if_pos smaller]⟩
    simpa only [wordCheck, if_pos smaller] using front
  · have load := wordLoad_effect i s
    have branch : u = t.advance 4 := by
      change (lessEdge i).step t = _
      unfold lessEdge
      rw [unsigned_branch, show t.reg 5 = _ from load.left, show t.reg 6 = _ from load.right,
        if_neg smaller]
    have mem : u.mem = s.mem := by rw [branch]; exact load.memory
    have offset : byteLength (leading (scalarWordIndex i + 3)) = scalarWordSite i + 12 := by
      fin_cases i <;> decide +kernel
    have fall : u.pc = s.pc + 12#64 := by
      rw [branch]
      change t.pc + 4#64 = _
      rw [load.ctrl, BitVec.add_assoc]
      rfl
    have nextPC : u.pc = base + BitVec.ofNat 64 (byteLength (leading (scalarWordIndex i + 3))) := by
      rw [offset, fall, pc, BitVec.ofNat_add, BitVec.add_assoc]
    have evenU : u.pc.toNat % 2 = 0 := by rw [fall]; exact even_add even 12 (by decide)
    have back : BorrowedSailTrace scope.protected u (observePolyCode [greaterEdge i] u)
        ((greaterEdge i).step u) := by
      apply segment (start := scalarWordIndex i + 3) (count := 1) [greaterEdge i]
        (textOfMemory text mem) nextPC evenU
      · fin_cases i <;> decide +kernel
      · fin_cases i <;> unfold ChunkPacked <;> decide +kernel
      · fin_cases i <;> decide +kernel
      · fin_cases i <;> decide +kernel
      · fin_cases i <;> decide +kernel
      · exact mem.symm ▸ permissions
      · intro e seen
        have empty : dataEvents [greaterEdge i] u = [] := rfl
        rw [empty] at seen
        contradiction
    refine ⟨observePolyCode (firstCompare i) s ++ observePolyCode [greaterEdge i] u, ?_, ?_⟩
    · simpa only [wordCheck, if_neg smaller] using front.append back
    · rw [if_neg smaller, ← first]
      rfl

set_option maxRecDepth 16000 in
theorem equalReject_replay {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText image base extent s) (pc : s.pc = base + 150#64)
    (even : s.pc.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem) :
    BorrowedSailTrace scope.protected s (observePolyCode [equalReject] s) (equalReject.step s) := by
  apply segment (start := 42) (count := 1) [equalReject] text pc even
  · decide +kernel
  · unfold ChunkPacked; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · exact permissions
  · intro e seen
    have empty : dataEvents [equalReject] s = [] := rfl
    rw [empty] at seen
    contradiction

theorem observeAppend (a b : List Op) (s : CPU) :
    observePolyCode (a ++ b) s = observePolyCode a s ++ observePolyCode b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i is ih => simp only [List.cons_append, observePolyCode, execute, List.foldl_cons, ih]

/-- The concrete instruction path selected by the public signature scalar. -/
def scanCode : List (Fin 4) → CPU → List Op
  | [], _ => [equalReject]
  | i :: rest, s =>
    if (signatureWord s i).toNat < (orderWord s i).toNat then firstCompare i
    else
      let front := firstCompare i ++ [greaterEdge i]
      if signatureWord s i = orderWord s i then front ++ scanCode rest (wordCheck i s)
      else front

def scalarCode (s : CPU) := orderSetup ++ scanCode (scalarPositions 4) (orderSetupState s)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem scanWords_replay {scope : BorrowScope} {base : Addr} (n : Nat) (bound : n ≤ 4) {s : CPU}
    (text : CallerText image base extent s) (pc : s.pc = base + BitVec.ofNat 64 (150 - 16 * n))
    (baseEven : base.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem)
    (grants : ∀ i (a : Access), a ∈ orderTaps i s → a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    ∃ events, BorrowedSailTrace scope.protected s events (scanWords (scalarPositions n) s) ∧
      events.length ≤ 4 * n + 1 ∧ events = observePolyCode (scanCode (scalarPositions n) s) s := by
  induction n generalizing s with
  | zero =>
    have even : s.pc.toNat % 2 = 0 := by rw [pc]; exact even_add baseEven 150 (by decide)
    exact ⟨_, equalReject_replay text pc even permissions, by rfl, rfl⟩
  | succ n ih =>
    let i : Fin 4 := ⟨n, by omega⟩
    have positions : scalarPositions (n + 1) = i :: scalarPositions n := by
      have hi : n ≤ 3 := by omega
      interval_cases n <;> rfl
    have location : scalarWordSite i = 150 - 16 * (n + 1) := by
      change 86 + 16 * (3 - n) = _
      omega
    have successor : scalarWordSite i + 16 = 150 - 16 * n := by rw [location]; omega
    have here : s.pc = base + BitVec.ofNat 64 (scalarWordSite i) := by rwa [location]
    have even : s.pc.toNat % 2 = 0 := by
      rw [here]
      apply even_add baseEven
      unfold scalarWordSite
      omega
    obtain ⟨front, step, observed⟩ := word_replay i text here even permissions (grants i)
    have length : front.length ≤ 4 := by
      rw [observed, Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
      split
      · change 3 ≤ 4; decide
      · change 4 ≤ 4; decide
    rw [positions]
    let t := wordCheck i s
    by_cases eq : signatureWord s i = orderWord s i
    · have shape := wordCheck_effect i base s here
      have next : t.pc = base + BitVec.ofNat 64 (150 - 16 * n) := by
        change (wordCheck i s).pc = _
        rw [shape.pc, eq, if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _), successor]
      have future (j : Fin 4) (a : Access) (seen : a ∈ orderTaps j t) :
          a.permitted t.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
        change a ∈ orderTaps j (wordCheck i s) at seen
        simp only [orderTaps, shape.signature, shape.table] at seen
        rw [show t.mem = s.mem from shape.memory]
        exact grants j a seen
      obtain ⟨back, tail, len, observeTail⟩ := ih (by omega) (textOfMemory text shape.memory) next
        (shape.memory.symm ▸ permissions) future
      have full := step.append tail
      refine ⟨front ++ back, ?_, by rw [List.length_append]; omega, ?_⟩
      · simpa only [scanWords, if_pos eq] using full
      · have notLess : ¬(signatureWord s i).toNat < (orderWord s i).toNat := by rw [eq]; omega
        have after : execute (firstCompare i ++ [greaterEdge i]) s = t := by
          unfold t wordCheck
          rw [if_neg notLess, firstCompare, List.append_assoc, Crypto.Poly1305.RISCV64.execute_append]
          rfl
        rw [observed, observeTail, if_neg notLess, scanCode, if_neg notLess, if_pos eq]
        rw [observeAppend (firstCompare i ++ [greaterEdge i]) _ s, after]
    · refine ⟨front, by simpa only [scanWords, if_neg eq] using step, by omega, ?_⟩
      rw [observed, scanCode, if_neg eq]


set_option maxRecDepth 16000 in
theorem scalarGate_replay {scope : BorrowScope} {base : Addr} {s : CPU}
    (text : CallerText image base extent s) (pc : s.pc = base + 78#64)
    (baseEven : base.toNat % 2 = 0) (permissions : ScopedPermissions scope s.mem)
    (grants : ∀ i (a : Access), a ∈ orderTaps i (orderSetupState s) →
      a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    ∃ events, BorrowedSailTrace scope.protected s events (scalarGate s) ∧ events.length ≤ 19 ∧
      events = observePolyCode (scalarCode s) s := by
  have even : s.pc.toNat % 2 = 0 := by rw [pc]; exact even_add baseEven 78 (by decide)
  have head := orderSetup_replay text pc even permissions
  have effect := orderSetup_effect s
  have entry : (orderSetupState s).pc = base + BitVec.ofNat 64 (150 - 16 * 4) := by
    rw [effect.1, pc, BitVec.add_assoc]
    rfl
  have future (i : Fin 4) (a : Access) (seen : a ∈ orderTaps i (orderSetupState s)) :
      a.permitted (orderSetupState s).mem = true ∧ RAMWindow a.span.1 a.span.2 := by
    rw [effect.2.2.2.2]
    exact grants i a seen
  obtain ⟨tail, path, length, observed⟩ := scanWords_replay 4 (by decide)
    (textOfMemory text effect.2.2.2.2) entry baseEven (effect.2.2.2.2.symm ▸ permissions) future
  refine ⟨_, head.append path, ?_, ?_⟩
  · rw [List.length_append, Crypto.Ed25519.PublicKey.RISCV64.observePolyCode_length]
    change 2 + tail.length ≤ 19
    omega
  · rw [scalarCode, observeAppend, observed]
    rfl

end Crypto.Ed25519.Verify.RISCV64
