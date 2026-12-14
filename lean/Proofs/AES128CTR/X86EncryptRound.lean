import Proofs.AES128CTR.X86EncryptRoundCalls
import Proofs.AES128CTR.X86SboxLeaf
import Proofs.AES128CTR.X86MixCall

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)

def encryptSubstituted (s : Cpu) : Cpu := executeSbox (encryptSboxEntry s)
def encryptMixed (s : Cpu) : Cpu := executeMixCall (encryptMixEntry (encryptSubstituted s))
def executeEncryptRound (s : Cpu) : Cpu := execute encryptRoundLatch (encryptMixed s)

def encryptReadPlanes (s : Cpu) (data : Val) : Planes 64 :=
  fun i => s.mem.readSize .q (laneAddress data i)

structure EncryptRoundTargets (base : Val) : Prop where
  sbox : canonical (base + BitVec.ofNat 64 sboxOffset) = true
  sboxCode : canonicalSpan (base + BitVec.ofNat 64 sboxOffset + 125#64) ((sboxOperations.map sboxSpan).sum + 29)
  mix : canonical (mixPC base 0) = true
  afterSbox : canonical (encryptPC base 0x43) = true
  afterMix : canonical (encryptPC base 0x69) = true
  loop : canonical (encryptPC base 0x3b) = true

structure EncryptRoundAccess (base : Val) (s : Cpu) : Prop where
  sbox : SboxLeafSeparation (encryptSboxEntry s)
  mix : MixLeafAccess base (mixSelected (encryptMixEntry (encryptSubstituted s)))
  selector : mixSelector (encryptMixEntry (encryptSubstituted s)) = if s.regs.get .r12 = 10#64 then 0#64 else 1#64
  dataOutsideCall : ∀ i j : Fin 8,
    8 ≤ (laneAddress (s.regs.get .rbp) i + BitVec.ofNat 64 j.val - encryptCallStack s).toNat
  keyOutside : ∀ i j : Fin 8,
    let p := laneAddress (encryptMixKey s) i + BitVec.ofNat 64 j.val
    8 ≤ (p - encryptCallStack s).toNat ∧
      352 ≤ (p - sboxStack (encryptSboxEntry s)).toNat ∧ 64 ≤ (p - s.regs.get .rbp).toNat

structure OutsideEncryptRound (s : Cpu) (p : Val) : Prop where
  data : 64 ≤ (p - s.regs.get .rbp).toNat
  stack : 360 ≤ (p - (s.regs.get .rsp - 360#64)).toNat

def EncryptSavedRegister (r : GPR) : Prop :=
  r = .rbx ∨ r = .rbp ∨ r = .r13 ∨ r = .r14 ∨ r = .r15

private theorem last_round (round : Fin 10) :
    (BitVec.ofNat 64 (round.val + 1) = 10#64) ↔ round.val = 9 := by
  fin_cases round <;> decide +kernel

attribute [local irreducible] execute executeSbox executeMix encryptSboxEntry encryptMixEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem encrypt_round_effect (base : Val) (s : Cpu) (round : Fin 10)
    (live : s.ms = none) (pc : s.rip = encryptPC base 0x3b)
    (index : s.regs.get .r12 = BitVec.ofNat 64 (round.val + 1))
    (targets : EncryptRoundTargets base) (access : EncryptRoundAccess base s) :
    let out := executeEncryptRound s
    encryptReadPlanes out (s.regs.get .rbp) =
      mixRound (substitute (encryptReadPlanes s (s.regs.get .rbp))) (encryptReadPlanes s (encryptMixKey s)) (round.val != 9) ∧
    (∀ r, EncryptSavedRegister r → out.regs.get r = s.regs.get r) ∧
    out.regs.get .r12 = BitVec.ofNat 64 (round.val + 2) ∧ out.regs.get .rsp = s.regs.get .rsp ∧ out.ms = none ∧
    out.rip = encryptPC base (if round.val + 1 < 10 then 0x3b else 0x72) ∧
    (∀ p, OutsideEncryptRound s p → out.mem.read p = s.mem.read p) := by
  let entry := encryptSboxEntry s
  let sub := encryptSubstituted s
  let raw := encryptMixEntry sub
  let ready := mixSelected raw
  let mixed := encryptMixed s
  obtain ⟨sboxCall, sboxArg, sboxRegs⟩ := encrypt_sbox_call_effect base s live pc targets.sbox
  have sboxCode : canonicalSpan (entry.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [sboxCall.pc]
    exact targets.sboxCode
  have sboxLink : canonical (entry.mem.readSize .q (entry.regs.get .rsp)) = true := by
    rw [sboxCall.link]
    exact targets.afterSbox
  obtain ⟨sboxValue, subSP, subPC, r12, r13, r14, r15, subLive, subKeep, subMem⟩ :=
    sbox_leaf_effect entry sboxCall.live access.sbox sboxCode sboxLink
  have subStack : sub.regs.get .rsp = s.regs.get .rsp := by
    change (executeSbox entry).regs.get .rsp = _
    rw [subSP, sboxCall.stack, encryptCallStack, BitVec.sub_add_cancel]
  have subSlot : encryptCallStack sub = encryptCallStack s := by unfold encryptCallStack; rw [subStack]
  have back : sub.rip = encryptPC base 0x43 := subPC.trans sboxCall.link
  have still (r : GPR) (saved : EncryptSavedRegister r ∨ r = .r12) : sub.regs.get r = s.regs.get r := by
    have result : sub.regs.get r = entry.regs.get r := by
      rcases saved with (rfl | rfl | rfl | rfl | rfl) | rfl
      · exact subKeep .rbx (Or.inl rfl)
      · exact subKeep .rbp (Or.inr rfl)
      · exact r13
      · exact r14
      · exact r15
      · exact r12
    exact result.trans (sboxRegs r (by rcases saved with (rfl | rfl | rfl | rfl | rfl) | rfl <;> decide)
      (by rcases saved with (rfl | rfl | rfl | rfl | rfl) | rfl <;> decide))
  have schedule := still .rbx (Or.inl (Or.inl rfl))
  have data := still .rbp (Or.inl (Or.inr (Or.inl rfl)))
  have n := still .r12 (Or.inr rfl)
  obtain ⟨mixCall, mixArgRaw, mixKeyRaw, mixMode, mixRegs⟩ := encrypt_mix_call_effect base sub subLive back targets.mix
  have selected (r : GPR) (other : r ≠ .rdx) : ready.regs.get r = raw.regs.get r :=
    mix_selected_reg _ _ other
  have mixArg := (selected .rdi (by decide)).trans mixArgRaw
  have mixKey := (selected .rsi (by decide)).trans mixKeyRaw
  have stackRaw := selected .rsp (by decide)
  have linkRaw : ready.mem.readSize .q (ready.regs.get .rsp) = raw.mem.readSize .q (raw.regs.get .rsp) := by
    rw [stackRaw]; rfl
  have mixLink : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by
    rw [linkRaw, mixCall.link]
    exact targets.afterMix
  obtain ⟨mixValue, mixKept, mixPC', mixSP, mixLive, mixMem, _⟩ :=
    mix_leaf_effect base ready access.mix (mix_selected_pc base raw mixCall.pc) mixCall.live mixLink
  have restoredStack : mixed.regs.get .rsp = s.regs.get .rsp := by
    change (executeMix ready).regs.get .rsp = _
    rw [mixSP, stackRaw, mixCall.stack, subSlot, encryptCallStack, BitVec.sub_add_cancel]
  have mixBack : mixed.rip = encryptPC base 0x69 := mixPC'.trans (linkRaw.trans mixCall.link)
  have mixIndex : mixed.regs.get .r12 = BitVec.ofNat 64 (round.val + 1) :=
    (mixKept .r12 (by decide) (by decide) (by decide)).trans
      ((selected _ (by decide)).trans ((mixRegs _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans (n.trans index)))
  obtain ⟨registers, memory, active, cursor⟩ :=
    encrypt_round_latch_effect base mixed round mixLive mixIndex mixBack targets.loop
  unfold executeEncryptRound
  refine ⟨?_, ?_, ?_, ?_, active, cursor, ?_⟩
  · have input : sourcePlanes entry = encryptReadPlanes s (s.regs.get .rbp) := by
      funext i
      unfold sourcePlanes encryptReadPlanes
      rw [sboxArg]
      apply Mem.readN_congr _ _ _ 8
      intro j allowed
      exact sboxCall.outside _ (access.dataOutsideCall i ⟨j, allowed⟩)
    have source : readMixPlanes ready .rdi = substitute (encryptReadPlanes s (s.regs.get .rbp)) := by
      have visible : readMixPlanes ready .rdi = encryptReadPlanes sub (s.regs.get .rbp) := by
        funext i
        unfold readMixPlanes encryptReadPlanes
        rw [mixArg, data]
        apply Mem.readN_congr _ _ _ 8
        intro j allowed
        apply mixCall.outside
        rw [subSlot]
        exact access.dataOutsideCall i ⟨j, allowed⟩
      have transformed : encryptReadPlanes sub (s.regs.get .rbp) = substitute (sourcePlanes entry) := by
        rw [← sboxArg]
        exact sboxValue
      rw [visible, transformed, input]
    have keys : readMixPlanes ready .rsi = encryptReadPlanes s (encryptMixKey s) := by
      have address : ready.regs.get .rsi = encryptMixKey s := by rw [mixKey, encryptMixKey, schedule, n]; rfl
      funext i
      unfold readMixPlanes encryptReadPlanes
      rw [address]
      apply Mem.readN_congr _ _ _ 8
      intro j width
      obtain ⟨slot, frame, dataSafe⟩ := access.keyOutside i ⟨j, width⟩
      exact (mixCall.outside _ (by rwa [subSlot])).trans
        ((subMem _ frame (by rwa [sboxArg])).trans (sboxCall.outside _ slot))
    have mode : mixColumnsEnabled ready = (round.val != 9) := by
      rw [show mixColumnsEnabled ready = _ from mix_selected_mode raw, access.selector]
      simp only [index, last_round]
      by_cases final : round.val = 9 <;> simp [final]
    have mixedArg : mixed.regs.get .rdi = s.regs.get .rbp :=
      (mixKept .rdi (by decide) (by decide) (by decide)).trans (mixArg.trans data)
    have result : encryptReadPlanes mixed (s.regs.get .rbp) = readMixPlanes mixed .rdi := by
      unfold encryptReadPlanes readMixPlanes
      rw [mixedArg]
    unfold encryptReadPlanes
    rw [memory]
    change encryptReadPlanes mixed (s.regs.get .rbp) = _
    have computed : readMixPlanes mixed .rdi = mixRound (readMixPlanes ready .rdi)
        (readMixPlanes ready .rsi) (mixColumnsEnabled ready) := mixValue
    rw [result, computed, source, keys, mode]
    rfl
  · intro r kept
    have stable : r ≠ .r12 ∧ keepRowRegister r ∧ r ≠ .rcx ∧ r ≠ .rdi ∧ r ≠ .rsi ∧ r ≠ .rdx ∧ r ≠ .rsp := by
      rcases kept with rfl | rfl | rfl | rfl | rfl <;> unfold keepRowRegister <;> decide
    obtain ⟨count, row, rcx, rdi, rsi, rdx, rsp⟩ := stable
    rw [registers, Regs.get_set_ne _ _ _ _ count.symm]
    exact (mixKept r row rcx rsp).trans ((selected r rdx).trans ((mixRegs r rdi rsi rdx row.1 rsp).trans (still r (Or.inl kept))))
  · rw [registers, Regs.get_set_same]
  · rw [registers, Regs.get_set_ne _ _ _ _ (by decide : GPR.r12 ≠ GPR.rsp)]
    exact restoredStack
  · intro p away
    have sboxBase : sboxStack entry = s.regs.get .rsp - 360#64 := by
      unfold sboxStack leafStack
      rw [sboxCall.stack]
      simp [encryptCallStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have callBase : encryptCallStack s = (s.regs.get .rsp - 360#64) + BitVec.ofNat 64 352 := by
      simp [encryptCallStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have link : 8 ≤ (p - encryptCallStack s).toNat := by
      rw [callBase]
      exact Crypto.ARM64.Imported.region_store_delta _ _ _ _ _ (by decide) away.stack
    have storage : 352 ≤ (p - sboxStack entry).toNat := by rw [sboxBase]; exact Nat.le_trans (by decide) away.stack
    have prologue := (mix_enter_effect ready mixCall.live).1
    have mixData : (mixEntry ready).regs.get .rdi = s.regs.get .rbp := by
      change (execute mixEnterCode ready).regs.get .rdi = _
      rw [prologue, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.rdi),
        Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ GPR.rdi), mixArg, data]
    have mixFrame : (mixEntry ready).regs.get .rsp = (s.regs.get .rsp - 360#64) + BitVec.ofNat 64 280 := by
      change (execute mixEnterCode ready).regs.get .rsp = _
      rw [prologue, Regs.get_set_ne _ _ _ _ (by decide : GPR.rcx ≠ GPR.rsp), Regs.get_set_same,
        mixStack, stackRaw, mixCall.stack, subSlot]
      simp [encryptCallStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    have mixSafe : OutsideMixWrites (mixEntry ready) p := by
      constructor
      · rw [mixData]
        exact away.data
      · intro _
        rw [mixFrame]
        exact Crypto.ARM64.Imported.region_store_delta _ _ _ _ _ (by decide) away.stack
    rw [memory]
    exact (mixMem p mixSafe).trans ((mixCall.outside p (by rw [subSlot]; exact link)).trans
      ((subMem p storage (by rw [sboxArg]; exact away.data)).trans (sboxCall.outside p link)))

end Crypto.AES128CTR.X86_64
