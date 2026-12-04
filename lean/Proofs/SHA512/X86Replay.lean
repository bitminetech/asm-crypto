import Proofs.SHA512.X86Effect
import Proofs.Poly1305.X86LeafPath

namespace Crypto.SHA512.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (DataByte ScalarLeaf dataAccesses operandAccess Event)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.Poly1305.X86_64 hiding linkPtr
open Crypto.ChaCha20.X86_64 (execute fromReg returnInstr)

def leaf : LeafImage := ⟨X86Code, bodyCode, .rsi, .rdi, 64, 72⟩

private theorem tail_eq : leaf.code = tailCode := rfl

private def loadAt (i : Fin 8) := loadWord .rax .rsi (BitVec.ofNat 64 (8 * i.val)) (rawWidth i.val)
private def storeAt (i : Fin 8) := saveWord .rdi (BitVec.ofNat 64 (8 * i.val)) .rax (rawWidth i.val)

private theorem cases_body {instr : Instr} (member : instr ∈ bodyCode) :
    (∃ i : Fin 8, instr = loadAt i ∨ instr = storeAt i) ∨ instr = zeroCount ∨ instr = setStatus := by
  have shape : copies 8 = (List.finRange 8).flatMap (fun i => [loadAt i, storeAt i]) := rfl
  simp only [bodyCode, shape, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with ⟨i, _, here⟩ | here
  · exact .inl ⟨i, here⟩
  · exact .inr here

private theorem classify {instr : Instr} (member : instr ∈ leaf.code) :
    (∃ i : Fin 8, instr = loadAt i ∨ instr = storeAt i) ∨ instr = zeroCount ∨ instr = setStatus ∨
      instr = returnInstr := by
  change instr ∈ bodyCode ++ [returnInstr] at member
  rcases List.mem_append.mp member with inside | last
  · rcases cases_body inside with load | zero | status
    · exact .inl load
    · exact .inr (.inl zero)
    · exact .inr (.inr (.inl status))
  · exact .inr (.inr (.inr (List.mem_singleton.mp last)))

private theorem scalar (i : Instr) (member : i ∈ leaf.code) : ScalarLeaf i := by
  rcases classify member with ⟨j, rfl | rfl⟩ | rfl | rfl | rfl
  · exact ⟨.mov .q _ _, rfl⟩
  · exact ⟨.mov .q _ _, rfl⟩
  · exact ⟨.mov .q _ _, rfl⟩
  · exact ⟨.mov .d _ _, rfl⟩
  · exact ⟨.ret, rfl⟩

private theorem addressShape (i : Instr) (member : i ∈ leaf.code) :
    (∀ s, localAccesses s i = some []) ∨
      (∀ s, localAccesses s i = some [⟨false, linkPtr s, 8⟩]) ∨
      (∃ off, off + 8 ≤ leaf.sourceBytes ∧
        ∀ s, localAccesses s i = some [⟨false, leaf.source s + BitVec.ofNat 64 off, 8⟩]) ∨
      (∃ off, off + 8 ≤ leaf.targetBytes ∧
        ∀ s, localAccesses s i = some [⟨true, leaf.target s + BitVec.ofNat 64 off, 8⟩]) := by
  rcases classify member with ⟨j, rfl | rfl⟩ | rfl | rfl | rfl
  · refine .inr (.inr (.inl ⟨8 * j.val, by change _ ≤ 64; have := j.isLt; omega, ?_⟩))
    intro s
    rw [scalar_accesses (scalar _ member)]
    simp [loadAt, loadWord, dataAccesses, operandAccess, leaf, LeafImage.source, fromReg, Ea.addr, Ea.offset, Size.bytes,
      BitVec.add_comm]
  · refine .inr (.inr (.inr ⟨8 * j.val, by change _ ≤ 72; have := j.isLt; omega, ?_⟩))
    intro s
    rw [scalar_accesses (scalar _ member)]
    simp [storeAt, saveWord, dataAccesses, operandAccess, leaf, LeafImage.target, fromReg, Ea.addr, Ea.offset, Size.bytes,
      BitVec.add_comm]
  · refine .inr (.inr (.inr ⟨64, by decide, ?_⟩))
    intro s
    rw [scalar_accesses (scalar _ member)]
    simp [zeroCount, storeImmediate, dataAccesses, operandAccess, leaf, LeafImage.target, fromReg, Ea.addr, Ea.offset, Size.bytes,
      BitVec.add_comm]
  · exact .inl (fun _ => rfl)
  · exact .inr (.inl (fun _ => rfl))

private theorem context (i : Instr) (member : i ∈ bodyCode) (s : Cpu) (live : s.ms = none) :
    (step i s).ms = none ∧ leaf.source (step i s) = leaf.source s ∧
      leaf.target (step i s) = leaf.target s ∧ linkPtr (step i s) = linkPtr s := by
  rcases cases_body member with ⟨j, rfl | rfl⟩ | rfl | rfl
  · rw [loadAt, load_word_effect _ _ _ _ _ live]
    simp (config := {decide := true}) [leaf, LeafImage.source, LeafImage.target, linkPtr, live, Regs.get_set_ne]
  · rw [storeAt, save_word_effect _ _ _ _ _ live]
    exact ⟨live, rfl, rfl, rfl⟩
  · rw [zeroCount, store_immediate_effect _ _ _ _ _ live]
    exact ⟨live, rfl, rfl, rfl⟩
  · rw [setStatus, immediate_effect _ _ _ (by decide) live]
    simp (config := {decide := true}) [leaf, LeafImage.source, LeafImage.target, linkPtr, live, Regs.get_set_ne]

def rules : LeafRules leaf where
  form i present := .scalar (scalar i present)
  accesses s i present := by
    rcases addressShape i present with none | back | ⟨off, bound, load⟩ | ⟨off, bound, store⟩
    · exact .inl (none s)
    · exact .inr (.inl (back s))
    · exact .inr (.inr (.inl ⟨off, bound, load s⟩))
    · exact .inr (.inr (.inr ⟨off, bound, store s⟩))
  context := context
  publicAccesses same i present := by
    rcases addressShape i present with none | back | ⟨off, _, load⟩ | ⟨off, _, store⟩
    · rw [none, none]
    · have stack := same.stack
      change linkPtr _ = linkPtr _ at stack
      rw [back, back, stack]
    · rw [load, load, same.source]
    · rw [store, store, same.target]

set_option maxRecDepth 8192 in
theorem path_checked : checkLeafPath leaf 7 tailCode = true := by decide +kernel

def leafEntry (s : Cpu) := step beginInstr s

set_option maxRecDepth 16384 in
theorem path {base : Val} {authority : Authority} {s : Cpu}
    (pc : s.rip = base) (live : s.ms = none) (code : loaded X86Code base s)
    (grants : LeafGrants leaf base authority (leafEntry s))
    (wx : ∀ p, authority.executable p → ¬authority.writable p) :
    ∃ events, Replay X86Code base authority s x86Ops events (x86Run s) := by
  have beginPC : (leafEntry s).rip = base + BitVec.ofNat 64 7 := by rw [leafEntry, begin_effect s live, pc]
  have beginLive : (leafEntry s).ms = none := by rw [leafEntry, begin_effect s live]; exact live
  have beginCode : loaded leaf.bytes base (leafEntry s) := by
    have mem : (leafEntry s).mem = s.mem := by rw [leafEntry, begin_effect s live]
    intro i hi
    change UInt8.ofBitVec ((leafEntry s).mem.read (base + BitVec.ofNat 64 i)) = _
    rw [mem]
    exact code i hi
  obtain ⟨events, rest⟩ := leaf_fragment rules path_checked (fun i h => tail_eq.symm ▸ h)
    beginPC beginCode beginLive grants wx
  have firstFetch : fetch X86Code base s = some beginInstr :=
    fetch_loaded code (by simpa using pc) (by decide : 0 < 2 ^ 64) (by decide +kernel)
  have firstGrants : PermittedAccesses authority s beginInstr [] := by
    refine ⟨?_, by simp⟩
    rintro p ⟨j, hj, rfl⟩
    rw [pc]
    exact grants.code _ (by
      change j < 7 at hj
      exact Nat.lt_trans hj (by decide +kernel))
  rw [code_parts]
  exact ⟨(s.rip, beginInstr, []) :: events, .step live firstFetch (.scalar ⟨.lea .q .rsi _, rfl⟩) rfl firstGrants rest⟩

theorem trace {base : Val} {a b : Authority} {s t outS outT : Cpu} {eventsS eventsT : List Event}
    (one : Replay X86Code base a s x86Ops eventsS outS) (other : Replay X86Code base b t x86Ops eventsT outT)
    (pc : s.rip = t.rip) (dest : buffer s = buffer t) (sp : linkPtr s = linkPtr t) :
    eventsS = eventsT := by
  rw [code_parts] at one other
  cases one with
  | step liveS _ _ accessS _ restS =>
    cases other with
    | step liveT _ _ accessT _ restT =>
      have headS : localAccesses s beginInstr = some [] := rfl
      have headT : localAccesses t beginInstr = some [] := rfl
      have data := Option.some.inj (accessS.symm.trans (headS.trans (headT.symm.trans accessT)))
      have addresses : SameLeafAddresses leaf (step beginInstr s) (step beginInstr t) := by
        rw [begin_effect s liveS, begin_effect t liveT]
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [pc]
        · change (s.regs.set .rsi (pool s)).get .rsi = (t.regs.set .rsi (pool t)).get .rsi
          simp [Regs.get_set_same, pool, pc]
        · simpa (config := {decide := true}) [leaf, LeafImage.target, buffer, Regs.get_set_ne] using dest
        · simpa (config := {decide := true}) [linkPtr, Crypto.Poly1305.X86_64.linkPtr, Regs.get_set_ne] using sp
      rw [pc, data, leaf_public_trace rules restS restT addresses path_checked (fun i h => tail_eq.symm ▸ h)]

end Crypto.SHA512.X86_64
