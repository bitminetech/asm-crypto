import Proofs.ChaCha20.X86BlockMemory
import Proofs.ChaCha20.X86Loop
import Proofs.HMACSHA256.ARM64Memory

namespace Crypto.ChaCha20.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open EthLib.Cryptography.ChaCha20Poly1305 (State)

private theorem store_congr (base : Val) (first second : Nat → BitVec 32) (mem : Arm64.Memory)
    (n : Nat) (same : ∀ i < n, first i = second i) :
    storeWords base first mem n = storeWords base second mem n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [storeWords]
    rw [ih (fun i hi => same i (by omega)), same n (by omega)]

private theorem store_append (base : Val) (words : Nat → BitVec 32) (mem : Arm64.Memory) (n k : Nat) :
    storeWords (wordAddress base n) (fun i => words (n + i)) (storeWords base words mem n) k =
      storeWords base words mem (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have address : wordAddress (wordAddress base n) k = wordAddress base (n + k) := by
      simp [wordAddress, Nat.mul_add, BitVec.ofNat_add, BitVec.add_assoc]
    rw [Nat.add_succ]
    simp only [storeWords, ih, address]
    rfl

def outputWords (s : Cpu) (i : Nat) : BitVec 32 :=
  if h : i < 16 then ((readWords s.xmm)[i]).toBitVec else 0#32

set_option maxHeartbeats 3500000 in
theorem store_effect (s : Cpu) :
    byteView (stored s).mem = storeWords (outputAddress s) (outputWords s) (byteView s.mem) 16 := by
  let a := s.writeMem128 (outputAddress s) (s.getXmm .x0)
  let b := a.writeMem128 (outputAddress s + 16#64) (s.getXmm .x1)
  let c := b.writeMem128 (outputAddress s + 32#64) (s.getXmm .x2)
  have storesRow (t : Cpu) (r : Fin 4) :
      byteView (t.writeMem128 (wordAddress (outputAddress s) (4 * r.val))
        (s.getXmm (row (Fin.ofNat 16 (4 * r.val))))).mem =
      storeWords (wordAddress (outputAddress s) (4 * r.val))
        (fun i => outputWords s (4 * r.val + i)) (byteView t.mem) 4 := by
    rw [store128_words]
    apply store_congr
    intro i hi
    have iFit : 4 * r.val + i < 16 := by have := r.isLt; omega
    let k : Slot := ⟨4 * r.val + i, iFit⟩
    have rowEq : row k = row (Fin.ofNat 16 (4 * r.val)) := by
      unfold row
      have bf : 4 * r.val < 16 := by have := r.isLt; omega
      have idx : (4 * r.val + i) / 4 = (4 * r.val % 16) / 4 := by
        rw [Nat.mod_eq_of_lt bf]
        omega
      change (match (4 * r.val + i) / 4 with | 0 => XmmReg.x0 | 1 => .x1 | 2 => .x2 | _ => .x3) = _
      exact congrArg (fun j : Nat => match j with | 0 => XmmReg.x0 | 1 => .x1 | 2 => .x2 | _ => .x3) idx
    have index : (Fin.ofNat 4 (4 * r.val + i)).val = i := by
      change (4 * r.val + i) % 4 = i
      omega
    simp only [outputWords, dif_pos iFit, readWords, Vector.getElem_ofFn]
    change _ = (lane (s.xmm.get (row k)) (Fin.ofNat 4 (4 * r.val + i))).toBitVec
    rw [rowEq, lane, index]
    rfl
  have zero : wordAddress (outputAddress s) 0 = outputAddress s := BitVec.add_zero _
  have first : byteView a.mem = storeWords (outputAddress s) (outputWords s) (byteView s.mem) 4 := by
    have eq := storesRow s 0
    simpa only [a, Nat.reduceMul, Fin.val_zero, Nat.zero_add, zero] using eq
  have second : byteView b.mem = storeWords (outputAddress s) (outputWords s) (byteView s.mem) 8 := by
    have eq := storesRow a 1
    change byteView b.mem = storeWords (wordAddress (outputAddress s) 4) (fun i => outputWords s (4 + i))
      (byteView a.mem) 4 at eq
    rw [first, store_append] at eq
    exact eq
  have third : byteView c.mem = storeWords (outputAddress s) (outputWords s) (byteView s.mem) 12 := by
    have eq := storesRow b 2
    change byteView c.mem = storeWords (wordAddress (outputAddress s) 8) (fun i => outputWords s (8 + i))
      (byteView b.mem) 4 at eq
    rw [second, store_append] at eq
    exact eq
  have fourth := storesRow c 3
  change byteView (stored s).mem =
    storeWords (wordAddress (outputAddress s) 12) (fun i => outputWords s (12 + i))
      (byteView c.mem) 4 at fourth
  rw [third, store_append] at fourth
  exact fourth

theorem stored_output (s : Cpu) :
    readBytes (byteView (stored s).mem) (outputAddress s) 64 =
      EthLib.Cryptography.ChaCha20Poly1305.serializeState (readWords s.xmm) := by
  apply read_serialized
  intro i
  rw [store_effect, storeWords_read _ _ _ _ (by decide) _ i.isLt]
  simp only [outputWords, dif_pos i.isLt]
  rfl

def runBlock (s : Cpu) : Cpu :=
  let start := execute setupCode s
  let mixed := runLoop 10 start
  let fed := execute feedCode mixed
  step returnInstr (execute stores fed)

structure BlockEntry (s : Cpu) : Prop where
  live : s.stopped = false
  constantBytes : s.readMem128 (s.rip + 0x480#64) = constantVector
  roundPC : canonical (s.rip + 53#64) = true
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  linkOutsideOutput : ∀ i < 8, 64 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i - outputAddress s).toNat

structure BlockResult (s out : Cpu) : Prop where
  reference : readBytes (byteView out.mem) (outputAddress s) 64 =
    Crypto.Reference.chacha20Block (readBytes (byteView s.mem) (keyAddress s) 32)
      (UInt32.ofBitVec (blockCounter s)) (readBytes (byteView s.mem) (nonceAddress s) 12)
  status : out.regs.get .rax = 0#64
  returns : out.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : out.regs.get .rsp = s.regs.get .rsp + 8#64
  live : out.stopped = false
  registers : ∀ r, r ≠ .rax → r ≠ .rsp → out.regs.get r = s.regs.get r
  exterior : ∀ a, 64 ≤ (a - outputAddress s).toNat → (byteView out.mem).cells a = (byteView s.mem).cells a

attribute [local irreducible] execute runLoop

set_option maxHeartbeats 6000000 in
theorem block_serial (s : Cpu) (entry : BlockEntry s) :
    BlockResult s (runBlock s) := by
  let start := execute setupCode s
  let work := runLoop 10 start
  let fed := execute feedCode work
  let written := execute stores fed
  have init := setup_effect s entry.live entry.constantBytes
  change start.getXmm .x0 = _ ∧ start.getXmm .x1 = _ ∧ start.getXmm .x2 = _ ∧
    start.getXmm .x3 = _ ∧ start.rip = _ ∧ start.regs = _ ∧ start.stopped = _ ∧ start.mem = _ at init
  have words := initialized_words s start init.1 init.2.1 init.2.2.1 init.2.2.2.1
  have loop := loop_effect 10 (by decide) start init.2.2.2.2.2.2.1
    (by rw [init.2.2.2.2.2.1, Regs.get_set_same]) (by rw [init.2.2.2.2.1]; exact entry.roundPC)
  change readWords work.xmm = _ ∧ work.rip = _ ∧ work.regs.get .rax = _ ∧ work.mem = _ ∧
    work.stopped = _ ∧ _ at loop
  have memory := loop.2.2.2.1.trans init.2.2.2.2.2.2.2
  have keep (r : GPR) (other : r ≠ .rax) : work.regs.get r = s.regs.get r := by
    rw [loop.2.2.2.2.2 r other, init.2.2.2.2.2.1, Regs.get_set_ne _ _ _ _ other.symm]
  have constPC : work.rip + 0x355#64 = s.rip + 0x480#64 := by
    rw [loop.2.1, init.2.2.2.2.1]
    simp [BitVec.add_assoc]
  have contents : work.readMem128 (work.rip + 0x355#64) = constantVector := by
    rw [constPC, readMem128_reference, memory, ← readMem128_reference]
    exact entry.constantBytes
  have report := feed_effect work loop.2.2.2.2.1 contents
  change readWords fed.xmm = _ ∧ fed.rip = _ ∧ fed.mem = _ ∧ fed.regs = _ ∧ fed.stopped = _ at report
  have stack : fed.regs.get .rsp = s.regs.get .rsp := by rw [report.2.2.2.1, keep _ (by decide)]
  have target : outputAddress fed = outputAddress s := by unfold outputAddress; rw [report.2.2.2.1, keep _ (by decide)]
  have f := stores_effect fed report.2.2.2.2
  change written = _ at f
  have storesMem : byteView written.mem =
      storeWords (outputAddress s) (outputWords fed) (byteView s.mem) 16 := by
    rw [f]
    change byteView (stored fed).mem = _
    rw [store_effect, target, report.2.2.1, memory]
  have currentStack : written.regs.get .rsp = s.regs.get .rsp := by rw [f]; exact stack
  have retWord : written.mem.readSize .q (written.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [currentStack, byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro i
    rw [storesMem]
    exact storeWords_outside _ _ _ _ (by decide) _ (entry.linkOutsideOutput i.val i.isLt)
  have finalLive : written.stopped = false := by rw [f]; exact report.2.2.2.2
  have finish := return_effect written finalLive (by rw [retWord]; exact entry.link)
  change BlockResult s (step returnInstr written)
  rw [finish]
  refine ⟨?_, ?_, retWord, ?_, finalLive, ?_, ?_⟩
  · change readBytes (byteView written.mem) _ _ = _
    rw [f]
    change readBytes (byteView (stored fed).mem) (outputAddress s) 64 = _
    rw [← target, stored_output, report.1, fed_words, loop.1, words, memory]
    have k : keyAddress work = keyAddress s := keep _ (by decide)
    have n : nonceAddress work = nonceAddress s := keep _ (by decide)
    have c : blockCounter work = blockCounter s := by
      rw [blockCounter, blockCounter, counterAddress, counterAddress, keep _ (by decide), memory]
    rw [k, n, c, read_initial, ← block_from_rounds]
  · change (written.regs.set .rsp _).get .rax = _
    rw [Regs.get_set_ne _ _ _ _ (by decide), f]
    change fed.regs.get .rax = _
    rw [report.2.2.2.1, loop.2.2.1]
  · change (written.regs.set .rsp _).get .rsp = _
    rw [Regs.get_set_same, currentStack]
  · intro r h hsp
    change (written.regs.set .rsp _).get r = _
    rw [Regs.get_set_ne _ _ _ _ hsp.symm, f]
    change fed.regs.get r = _
    rw [report.2.2.2.1, keep _ h]
  · intro a ha
    change (byteView written.mem).cells a = _
    rw [storesMem]
    exact storeWords_outside _ _ _ _ (by decide) _ ha

end Crypto.ChaCha20.X86_64
