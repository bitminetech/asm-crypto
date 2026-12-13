import Proofs.Ed25519Verify.X86RootDecode

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event savedReg)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority loadWord load_word_effect)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.SHA512Block.X86_64 (blockObservation)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText observedDataGrants)
open Crypto.Ed25519.Sign.X86_64 (Replay seed_events)

structure GateRead (auth : Authority) (s : Cpu) : Prop where
  sig : ∀ j < 32, canonical (s.regs.get .r12 + 32#64 + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .r12 + 32#64 + BitVec.ofNat 64 j)
  order : ∀ j < 32, canonical (s.regs.get .rcx + BitVec.ofNat 64 j) = true ∧
    auth.readable (s.regs.get .rcx + BitVec.ofNat 64 j)

private theorem grant_word {auth : Authority} {a : Val}
    (f : ∀ j < 32, canonical (a + BitVec.ofNat 64 j) = true ∧ auth.readable (a + BitVec.ofNat 64 j))
    (o : Nat) (fits : o + 8 ≤ 32) :
    ∀ b : DataAccess, b ∈ [⟨false, a + BitVec.ofNat 64 o, 8⟩] → ∀ p, DataByte b p →
      canonical p = true ∧ if b.write then auth.writable p else auth.readable p := by
  intro b h p byte
  rw [List.mem_singleton] at h
  subst b
  obtain ⟨j, fit, rfl⟩ := byte
  change j < 8 at fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact f _ (by omega)

private theorem compare_grants {auth : Authority} {s : Cpu} (g : GateRead auth s)
    (carry : Bool) (off : Nat) (fit : off+8 ≤ 32) (live : s.ms = none) :
    observedDataGrants auth (compareWord carry (BitVec.ofNat 64 off)) s := by
  have loadedWord := load_word_effect s .rax .r12 (32#64 + BitVec.ofNat 64 off) 5 live
  cases carry <;> simp only [compareWord, observedDataGrants, Bool.false_eq_true, if_false, if_true]
  all_goals refine ⟨⟨[⟨false, s.regs.get .r12 + 32#64 + BitVec.ofNat 64 off, 8⟩], ?_, grant_word g.sig off fit⟩,
      ⟨[⟨false, s.regs.get .rcx + BitVec.ofNat 64 off, 8⟩], ?_, grant_word g.order off fit⟩, trivial⟩
  all_goals try rw [loadedWord]
  all_goals simp (config := {decide := true}) [loadWord, fromReg, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, loadedWord, Ea.addr, Ea.offset,
    Regs.get_set_ne, BitVec.add_assoc]

private theorem GateRead.preserved {auth s t carry off} (g : GateRead auth s)
    (w : WordComparison carry off s t) : GateRead auth t := by
  constructor
  · rw [w.saved .r12 (by decide)]
    exact g.sig
  · rw [w.saved .rcx (by decide)]
    exact g.order

private theorem append_grants {auth : Authority} {a b : List Instr} {s : Cpu}
    (left : observedDataGrants auth a s) (right : observedDataGrants auth b (execute a s)) :
    observedDataGrants auth (a ++ b) s := by
  induction a generalizing s with
  | nil => exact right
  | cons i tail ih => exact ⟨left.1, ih left.2 right⟩

private theorem all_compare_grants {auth : Authority} {s : Cpu} (g : GateRead auth s)
    (live : s.ms = none) :
    observedDataGrants auth (compareWords ++ [orderBranch]) s := by
  let a := compareWord false 0
  let b := compareWord true 8
  let c := compareWord true 16
  let d := compareWord true 24
  let s1 := execute a s
  let s2 := execute b s1
  let s3 := execute c s2
  have one := word_compare false 0 s live
  have two := word_compare true 8 s1 one.live
  have three := word_compare true 16 s2 two.live
  have g1 := g.preserved one
  have g2 := g1.preserved two
  have g3 := g2.preserved three
  have c1 := compare_grants g false 0 (by decide) live
  have c2 := compare_grants g1 true 8 (by decide) one.live
  have c3 := compare_grants g2 true 16 (by decide) two.live
  have c4 := compare_grants g3 true 24 (by decide) three.live
  have tail : observedDataGrants auth [orderBranch] (execute d s3) := ⟨⟨[], rfl, by simp⟩, trivial⟩
  have seq := append_grants c1 (append_grants c2 (append_grants c3 (append_grants c4 tail)))
  simpa only [compareWords, List.append_assoc] using seq

private theorem block_append (a b : List Instr) (s : Cpu) :
    blockObservation (a ++ b) s = blockObservation a s ++ blockObservation b (execute a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.cons_append, blockObservation, ih, List.cons_append]
    rfl

theorem compare_word_public {s t : Cpu} (carry : Bool) (off : Val)
    (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (sig : s.regs.get .r12 = t.regs.get .r12)
    (order : s.regs.get .rcx = t.regs.get .rcx) :
    blockObservation (compareWord carry off) s = blockObservation (compareWord carry off) t := by
  have a := load_word_effect s .rax .r12 (32#64 + off) 5 ls
  have b := load_word_effect t .rax .r12 (32#64 + off) 5 lt
  cases carry <;> simp only [compareWord, blockObservation, Bool.false_eq_true, if_false, if_true]
  all_goals rw [a, b]
  all_goals simp (config := {decide := true}) [loadWord, fromReg, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset,
    Regs.get_set_ne, pc, sig, order]

private theorem word_public_next {s t} (carry : Bool) (off : Val) (ls : s.ms = none) (lt : t.ms = none)
    (common : s.rip = t.rip ∧ s.regs.get .r12 = t.regs.get .r12 ∧ s.regs.get .rcx = t.regs.get .rcx) :
    let a := execute (compareWord carry off) s
    let b := execute (compareWord carry off) t
    a.rip = b.rip ∧ a.regs.get .r12 = b.regs.get .r12 ∧ a.regs.get .rcx = b.regs.get .rcx := by
  have one := word_compare carry off s ls
  have two := word_compare carry off t lt
  exact ⟨one.pc.trans (common.1 ▸ two.pc.symm),
    (one.saved .r12 (by decide)).trans (common.2.1.trans (two.saved .r12 (by decide)).symm),
    (one.saved .rcx (by decide)).trans (common.2.2.trans (two.saved .rcx (by decide)).symm)⟩

def scalarGateCode := [loadOrder] ++ compareWords ++ [orderBranch]

theorem scalar_gate_public {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (sig : s.regs.get .r12 = t.regs.get .r12) :
    blockObservation scalarGateCode s = blockObservation scalarGateCode t := by
  let a := step loadOrder s
  let b := step loadOrder t
  have liveA : a.ms = none := by unfold a; rw [order_lea s ls]; exact ls
  have liveB : b.ms = none := by unfold b; rw [order_lea t lt]; exact lt
  have start : a.rip = b.rip ∧ a.regs.get .r12 = b.regs.get .r12 ∧ a.regs.get .rcx = b.regs.get .rcx := by
    unfold a b
    rw [order_lea s ls, order_lea t lt]
    simp (config := {decide := true}) [Regs.get_set_ne, pc, sig]
  have l1 := (word_compare false 0 a liveA).live
  have r1 := (word_compare false 0 b liveB).live
  have l2 := (word_compare true 8 _ l1).live
  have r2 := (word_compare true 8 _ r1).live
  have l3 := (word_compare true 16 _ l2).live
  have r3 := (word_compare true 16 _ r2).live
  have pp1 := word_public_next false 0 liveA liveB start
  have pp2 := word_public_next true 8 l1 r1 pp1
  have pp3 := word_public_next true 16 l2 r2 pp2
  have pp4 := word_public_next true 24 l3 r3 pp3
  have eq1 := compare_word_public false 0 liveA liveB start.1 start.2.1 start.2.2
  have eq2 := compare_word_public true 8 l1 r1 pp1.1 pp1.2.1 pp1.2.2
  have eq3 := compare_word_public true 16 l2 r2 pp2.1 pp2.2.1 pp2.2.2
  have eq4 := compare_word_public true 24 l3 r3 pp3.1 pp3.2.1 pp3.2.2
  change [(s.rip,loadOrder,[])] ++ blockObservation (compareWords ++ [orderBranch]) a =
    [(t.rip,loadOrder,[])] ++ blockObservation (compareWords ++ [orderBranch]) b
  simp only [pc, compareWords, List.append_assoc, block_append, eq1, eq2, eq3, eq4]
  simp only [blockObservation, show Crypto.BlsFpNeg.X86_64.localAccesses _ orderBranch = some [] from rfl]
  rw [pp4.1]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3500000 in
theorem scalar_gate_replay {base scope s auth}
    (pc : s.rip = base + 56#64) (live : s.ms = none)
    (text : loaded image base s) (code : CodeAuthority image base auth)
    (rights : ScopedAuthority scope auth)
    (owned : ∀ j < byteLength image, scope.protected (base + BitVec.ofNat 64 j))
    (grants : GateRead auth (step loadOrder s))
    (finish : (scalarGate s).ms = none) :
    Replay scope s (blockObservation scalarGateCode s) (scalarGate s) := by
  have all : observedDataGrants auth scalarGateCode s :=
    ⟨⟨[], rfl, by simp⟩, all_compare_grants grants (by rw [order_lea s live]; exact live)⟩
  have checked : checkedFragment decode image 56 scalarGateCode = true := by decide +kernel
  have placed := fragmentPlacement_fromText checked pc text code all finish
  obtain ⟨events, replay⟩ := placed.replay
  rw [← seed_events replay]
  exact Replay.ofSeed replay rights owned

#print axioms scalar_gate_replay

end Crypto.Ed25519.Verify.X86_64
