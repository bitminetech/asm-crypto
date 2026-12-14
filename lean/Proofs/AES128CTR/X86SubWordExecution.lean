import Proofs.AES128CTR.X86SubWordPhases

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read32 byteView_read64)

def subWordForward (s : Cpu) : Cpu := subWordTranspose s false
def subWordSubstituted (s : Cpu) : Cpu := subWordSubstitution (subWordForward s)
def executeSubWord (s : Cpu) : Cpu := subWordTranspose (subWordSubstituted s) true

structure SubWordAccess (base : Val) (s : Cpu) : Prop where
  forward : EncryptBitsliceAccess base (enterSubWordCall s .forward) false
  substitution : SboxLeafSeparation (enterSubWordCall (subWordForward s) .substitution)
  inverse : EncryptBitsliceAccess base (enterSubWordCall (subWordSubstituted s) .inverse) true
  bitslice : canonical (encryptBitslicePC base) = true
  sbox : canonical (base + BitVec.ofNat 64 sboxOffset) = true
  sboxCode : canonicalSpan (base + BitVec.ofNat 64 sboxOffset + 125#64) ((sboxOperations.map sboxSpan).sum + 29)
  returnForward : canonical (expandPC base 0xc6) = true
  returnSubstitute : canonical (expandPC base 0xd3) = true
  returnInverse : canonical (expandPC base 0xe7) = true

theorem SubWordPhaseResult.append {s t u : Cpu} {f g : Planes 64 → Planes 64} {ret prev : Val}
    (first : SubWordPhaseResult s t f prev) (second : SubWordPhaseResult t u g ret) :
    SubWordPhaseResult s u (g ∘ f) ret := by
  have buffer : subWordBuffer t = subWordBuffer s := congrArg (· + 176#64) first.stack
  refine ⟨?_, fun r keep => (second.regs r keep).trans (first.regs r keep),
    second.stack.trans first.stack, second.live, second.pc, ?_⟩
  · have phase := second.data
    rw [buffer, first.data] at phase
    exact phase
  · intro p away
    have safe : OutsideSubWord t p := ⟨by rw [buffer]; exact away.buffer, by rw [first.stack]; exact away.stack⟩
    exact (second.frame p safe).trans (first.frame p away)

set_option maxRecDepth 8192 in
theorem execute_subword_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = expandPC base 0xb2)
    (access : SubWordAccess base s) :
    SubWordPhaseResult s (executeSubWord s) (unbitslice ∘ substitute ∘ bitslice) (expandPC base 0xe7) := by
  have first := subword_transpose_effect base s false live pc access.bitslice access.returnForward access.forward
  have subst := subword_substitution_effect base (subWordForward s) first.live first.pc access.sbox access.sboxCode
    access.returnSubstitute access.substitution
  have last := subword_transpose_effect base (subWordSubstituted s) true subst.live subst.pc access.bitslice
    access.returnInverse access.inverse
  exact (first.append subst).append last

def executeRotateSubWord (s : Cpu) : Cpu := executeSubWord (rotateSubWordEntry s)

set_option maxRecDepth 8192 in
theorem rotate_subword_effect (base : Val) (s : Cpu) (live : s.ms = none) (pc : s.rip = expandPC base 0x46)
    (access : SubWordAccess base (rotateSubWordEntry s)) :
    let out := executeRotateSubWord s
    (out.mem.readSize .d (subWordBuffer s)).setWidth 32 = subWord32 (((s.regs.get .r14).setWidth 32).rotateRight 8) ∧
    out.regs.get .rsp = s.regs.get .rsp ∧
    (∀ r, SubWordKept r → out.regs.get r = s.regs.get r) ∧
    out.rip = expandPC base 0xe7 ∧ out.ms = none ∧
    (∀ p, OutsideSubWord s p → out.mem.read p = s.mem.read p) := by
  let entered := rotateSubWordEntry s
  let out := executeRotateSubWord s
  obtain ⟨input, enterReg, enterLive, enterPC, enterMem⟩ := rotate_subword_entry_effect s live
  have atCall : entered.rip = expandPC base 0xb2 := by
    rw [show entered.rip = _ from enterPC, pc, expandPC, expandPC, BitVec.add_assoc]
    rfl
  have enteredSP : entered.regs.get .rsp = s.regs.get .rsp := enterReg _ (by decide)
  have pointer : subWordBuffer entered = subWordBuffer s := congrArg (· + 176#64) enteredSP
  have result := execute_subword_effect base entered enterLive atCall access
  refine ⟨?_, result.stack.trans enteredSP, ?_, result.pc, result.live, ?_⟩
  · let words := encryptReadPlanes entered (subWordBuffer entered)
    have data := congrArg (fun p : Planes 64 => (p 0).setWidth 32) result.data
    have atInput : (words 0).setWidth 32 = ((s.regs.get .r14).setWidth 32).rotateRight 8 := by
      unfold words encryptReadPlanes
      rw [laneAddress, show BitVec.ofNat 64 (8 * (0 : Fin 8).val) = 0#64 from rfl, BitVec.add_zero, pointer]
      exact input
    have low : (encryptReadPlanes out (subWordBuffer entered) 0).setWidth 32 =
        (out.mem.readSize .d (subWordBuffer s)).setWidth 32 := by
      unfold encryptReadPlanes
      rw [laneAddress, show BitVec.ofNat 64 (8 * (0 : Fin 8).val) = 0#64 from rfl, BitVec.add_zero, pointer,
        byteView_read64, low_half_read64, byteView_read32]
    change (encryptReadPlanes out (subWordBuffer entered) 0).setWidth 32 = _ at data
    exact low.symm.trans (data.trans ((firstWord_substitute words).trans (congrArg subWord32 atInput)))
  · intro r keep
    have other : r ≠ .r14 := by rcases keep with rfl | rfl | rfl | rfl <;> decide
    exact (result.regs r keep).trans (enterReg r other)
  · intro p away
    have safe : OutsideSubWord entered p := ⟨by rw [pointer]; exact away.buffer, by rw [enteredSP]; exact away.stack⟩
    exact (result.frame p safe).trans (enterMem p away.buffer)

end Crypto.AES128CTR.X86_64
