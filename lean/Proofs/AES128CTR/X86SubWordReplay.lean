import Proofs.AES128CTR.X86SubWordExecution
import Proofs.AES128CTR.X86BitsliceLeafReplay
import Proofs.AES128CTR.X86SboxLeafReplay
import Proofs.AES128CTR.X86CallData

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataPermitted execute_append)
open Crypto.X86_64 (DataByte)

theorem expand_at (base : Val) (off : Nat) :
    expandPC base off = CtrRoutine.expand.address base + BitVec.ofNat 64 off := by
  unfold expandPC CtrRoutine.address
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem subword_call_checked (site : SubWordCall) :
    checkFragment .expand site.offset (site.arguments ++ [site.call]) = true := by
  cases site <;> decide +kernel

structure SubWordPermissions (base : Val) (a : Authority) (s : Cpu) : Prop where
  stackRead : ∀ n, n + 8 ≤ 360 → DataPermitted a ⟨false, s.regs.get .rsp - 360#64 + BitVec.ofNat 64 n, 8⟩
  stackWrite : ∀ n, n + 8 ≤ 360 → DataPermitted a ⟨true, s.regs.get .rsp - 360#64 + BitVec.ofNat 64 n, 8⟩
  dataRead : ∀ n, n + 8 ≤ 64 → DataPermitted a ⟨false, subWordBuffer s + BitVec.ofNat 64 n, 8⟩
  dataWrite : ∀ n, n + 8 ≤ 64 → DataPermitted a ⟨true, subWordBuffer s + BitVec.ofNat 64 n, 8⟩
  transpose : TransposePermissions base a
  bitReadOnly : ∀ ph : Fin 3, ∀ p, DataByte ⟨false, base + BitVec.ofNat 64 (bitMaskOffset ph), 8⟩ p → ¬a.writable p
  byteReadOnly : ∀ i : Fin 12, ∀ p, DataByte ⟨false, base + BitVec.ofNat 64 (byteMaskOffset i), 8⟩ p → ¬a.writable p
  direction : ∀ inverse, DataPermitted a ⟨false, bitsliceDirectionAddress base inverse, 8⟩

theorem SubWordPermissions.transport {base : Val} {a : Authority} {s t : Cpu}
    (perms : SubWordPermissions base a s) (sp : t.regs.get .rsp = s.regs.get .rsp) :
    SubWordPermissions base a t := by
  have source : subWordBuffer t = subWordBuffer s := congrArg (· + 176#64) sp
  exact ⟨fun n fit => by rw [sp]; exact perms.stackRead n fit,
    fun n fit => by rw [sp]; exact perms.stackWrite n fit,
    fun n fit => by rw [source]; exact perms.dataRead n fit,
    fun n fit => by rw [source]; exact perms.dataWrite n fit,
    perms.transpose, perms.bitReadOnly, perms.byteReadOnly, perms.direction⟩

private theorem call_data (base : Val) (a : Authority) (s : Cpu) (site : SubWordCall) (live : s.ms = none)
    (perms : SubWordPermissions base a s) : DataGrants a (site.arguments ++ [site.call]) s := by
  obtain ⟨_, _, regs, _, _, running⟩ := subword_arguments_effect s site live
  have slot : s.regs.get .rsp - 8#64 = s.regs.get .rsp - 360#64 + BitVec.ofNat 64 352 := by
    simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  exact direct_call_data a s site.arguments site.displacement running (by cases site <;> decide +kernel)
    (by cases site <;> decide +kernel) (regs .rsp (by decide) (by decide))
    (by rw [slot]; exact perms.stackWrite 352 (by decide))

private theorem call_enter (s : Cpu) (site : SubWordCall) :
    execute (site.arguments ++ [site.call]) s = enterSubWordCall s site := by
  rw [execute_append]
  rfl

private theorem call_frame (s ready : Cpu) (sp : ready.regs.get .rsp = encryptCallStack s) :
    leafStack ready = s.regs.get .rsp - 360#64 + BitVec.ofNat 64 320 := by
  simp [leafStack, sp, encryptCallStack, BitVec.sub_eq_add_neg, BitVec.add_assoc]

def subWordCallEvents (s : Cpu) (site : SubWordCall) : List Crypto.X86_64.Event :=
  observations (site.arguments ++ [site.call]) s

def subWordTransposeEvents (s : Cpu) (inverse : Bool) : List Crypto.X86_64.Event :=
  let site := subWordTransposeSite inverse
  subWordCallEvents s site ++ bitsliceEvents (enterSubWordCall s site)

def subWordSubstituteEvents (s : Cpu) : List Crypto.X86_64.Event :=
  subWordCallEvents s .substitution ++ sboxEvents (enterSubWordCall s .substitution)

def subWordEvents (s : Cpu) : List Crypto.X86_64.Event :=
  (subWordTransposeEvents s false ++ subWordSubstituteEvents (subWordForward s)) ++
    subWordTransposeEvents (subWordSubstituted s) true

attribute [local irreducible] executeBitslice executeSbox

set_option maxRecDepth 8192 in
private theorem subword_transpose_observed (base : Val) (a : Authority) (s : Cpu) (inverse : Bool)
    (live : s.ms = none) (pc : s.rip = expandPC base (subWordTransposeSite inverse).offset)
    (dest : canonical (encryptBitslicePC base) = true)
    (ret : canonical (expandPC base (subWordTransposeSite inverse).next) = true)
    (access : EncryptBitsliceAccess base (enterSubWordCall s (subWordTransposeSite inverse)) inverse)
    (perms : SubWordPermissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (subWordTransposeEvents s inverse) (subWordTranspose s inverse) ∧ (subWordTransposeEvents s inverse).length ≤ 370 := by
  let site := subWordTransposeSite inverse
  let ready := enterSubWordCall s site
  have target : base + BitVec.ofNat 64 site.callee = encryptBitslicePC base := by cases inverse <;> rfl
  obtain ⟨call, ptr, _, _⟩ := enter_subword_call_effect base s site live pc (by rwa [target])
  have called := fragment_observed (subword_call_checked site) (pc.trans (expand_at base _))
    code entry (call_data base a s site live perms) (by rw [call_enter]; exact call.live)
  rw [call_enter] at called
  have returnTarget : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by rw [call.link]; exact ret
  have frame := call_frame s ready call.stack
  have rights : BitslicePermissions base a ready := by
    refine ⟨perms.transpose, perms.bitReadOnly, perms.byteReadOnly, ?_, ?_, ?_, by rw [access.directionPointer]; exact perms.direction inverse, ?_⟩
    · intro i
      rw [frame, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact perms.stackWrite _ (by have := i.isLt; omega)
    · intro i
      rw [frame, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact perms.stackRead _ (by have := i.isLt; omega)
    · intro i
      rw [laneAddress, ptr]
      exact perms.dataRead _ (by have := i.isLt; omega)
    · intro i
      rw [laneAddress, ptr]
      exact perms.dataWrite _ (by have := i.isLt; omega)
  obtain ⟨transposed, tailSize⟩ := bitslice_native_observed base a ready call.live (call.pc.trans target)
    access.branches access.literals access.workspace returnTarget rights (called.keeps_code entry code) entry
  have count : (site.arguments ++ [site.call]).length = 3 := by cases inverse <;> rfl
  exact ⟨called.append transposed, by
    change ((observations (site.arguments ++ [site.call]) s) ++ bitsliceEvents ready).length ≤ 370
    rw [List.length_append, observations_length, count]
    omega⟩

set_option maxRecDepth 8192 in
private theorem subword_substitution_observed (base : Val) (a : Authority) (s : Cpu)
    (live : s.ms = none) (pc : s.rip = expandPC base 0xc6)
    (dest : canonical (base + BitVec.ofNat 64 sboxOffset) = true)
    (span : canonicalSpan (base + BitVec.ofNat 64 sboxOffset + 125#64) ((sboxOperations.map sboxSpan).sum + 29))
    (ret : canonical (expandPC base 0xd3) = true)
    (access : SboxLeafSeparation (enterSubWordCall s .substitution))
    (perms : SubWordPermissions base a s) (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (subWordSubstituteEvents s) (subWordSubstitution s) ∧
      (subWordSubstituteEvents s).length ≤ 90 + 321 * sboxOperations.length := by
  let ready := enterSubWordCall s .substitution
  obtain ⟨call, ptr, _, _⟩ := enter_subword_call_effect base s .substitution live pc dest
  have called := fragment_observed (subword_call_checked .substitution) (pc.trans (expand_at base _))
    code entry (call_data base a s .substitution live perms) (by rw [call_enter]; exact call.live)
  rw [call_enter] at called
  have returnTarget : canonical (ready.mem.readSize .q (ready.regs.get .rsp)) = true := by rw [call.link]; exact ret
  have span' : canonicalSpan (ready.rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [call.pc]
    exact span
  have saved := call_frame s ready call.stack
  have scratch : sboxStack ready = s.regs.get .rsp - 360#64 := by
    rw [sboxStack, saved, BitVec.add_sub_cancel]
  have rights : SboxPermissions a ready := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [saved, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact perms.stackWrite _ (by have := i.isLt; omega)
    · intro i
      rw [saved, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact perms.stackRead _ (by have := i.isLt; omega)
    · intro n fit
      rw [scratch]
      exact perms.stackRead n (by omega)
    · intro n fit
      rw [scratch]
      exact perms.stackWrite n (by omega)
    · intro n fit
      rw [ptr]
      exact perms.dataRead n fit
    · intro n fit
      rw [ptr]
      exact perms.dataWrite n fit
  obtain ⟨ran, size⟩ := sbox_leaf_native_observed base a ready call.live call.pc access span' returnTarget rights
    (called.keeps_code entry code) entry
  exact ⟨called.append ran, by
    simp only [subWordSubstituteEvents, subWordCallEvents, List.length_append, observations_length,
      show (SubWordCall.substitution.arguments ++ [SubWordCall.substitution.call]).length = 2 from rfl]
    change (sboxEvents (enterSubWordCall s .substitution)).length ≤ _ at size
    omega⟩

def subWordBudget : Nat := 830 + 321 * sboxOperations.length

set_option maxRecDepth 8192 in
theorem subword_observed (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none) (pc : s.rip = expandPC base 0xb2)
    (access : SubWordAccess base s) (perms : SubWordPermissions base a s)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    CtrNativeRun base a s (subWordEvents s) (executeSubWord s) ∧ (subWordEvents s).length ≤ subWordBudget := by
  let packed := subWordForward s
  let substituted := subWordSubstituted s
  obtain ⟨forward, headSize⟩ := subword_transpose_observed base a s false live pc access.bitslice
    access.returnForward access.forward perms code entry
  have first := subword_transpose_effect base s false live pc access.bitslice access.returnForward access.forward
  obtain ⟨ran, bodySize⟩ := subword_substitution_observed base a packed first.live first.pc access.sbox access.sboxCode
    access.returnSubstitute access.substitution (perms.transport first.stack) (forward.keeps_code entry code) entry
  have front := forward.append ran
  have middle := subword_substitution_effect base packed first.live first.pc access.sbox access.sboxCode
    access.returnSubstitute access.substitution
  obtain ⟨inverse, tailSize⟩ := subword_transpose_observed base a substituted true middle.live middle.pc access.bitslice
    access.returnInverse access.inverse (perms.transport (middle.stack.trans first.stack)) (front.keeps_code entry code) entry
  change (subWordSubstituteEvents (subWordForward s)).length ≤ _ at bodySize
  change (subWordTransposeEvents (subWordSubstituted s) true).length ≤ 370 at tailSize
  exact ⟨front.append inverse, by simp only [subWordEvents, subWordBudget, List.length_append]; omega⟩

theorem subword_native (base : Val) (a : Authority) (s : Cpu) (live : s.ms = none) (pc : s.rip = expandPC base 0xb2)
    (access : SubWordAccess base s) (perms : SubWordPermissions base a s)
    (code : CtrCodeLoaded base s) (entry : CtrCodeAuthority base a) :
    ∃ events, CtrNativeRun base a s events (executeSubWord s) ∧ events.length ≤ subWordBudget :=
  ⟨_, subword_observed base a s live pc access perms code entry⟩

private theorem subword_call_public (site : SubWordCall) {s t : Cpu} (pc : s.rip = t.rip)
    (sp : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none) :
    subWordCallEvents s site = subWordCallEvents t site := by
  obtain ⟨_, _, keepS, _, _, runS⟩ := subword_arguments_effect s site liveS
  obtain ⟨_, _, keepT, _, _, runT⟩ := subword_arguments_effect t site liveT
  exact direct_call_public (args := site.arguments) site.displacement pc (by cases site <;> decide +kernel)
    runS runT ((keepS .rsp (by decide) (by decide)).trans (sp.trans (keepT .rsp (by decide) (by decide)).symm))

set_option maxRecDepth 8192 in
private theorem subword_transpose_public (base : Val) (inverse : Bool) {s t : Cpu}
    (cursor : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = expandPC base (subWordTransposeSite inverse).offset)
    (target : canonical (encryptBitslicePC base) = true)
    (a : EncryptBitsliceAccess base (enterSubWordCall s (subWordTransposeSite inverse)) inverse)
    (b : EncryptBitsliceAccess base (enterSubWordCall t (subWordTransposeSite inverse)) inverse) :
    subWordTransposeEvents s inverse = subWordTransposeEvents t inverse := by
  let site := subWordTransposeSite inverse
  have atLeaf : base + BitVec.ofNat 64 site.callee = encryptBitslicePC base := by cases inverse <;> rfl
  have dest : canonical (base + BitVec.ofNat 64 site.callee) = true := by rwa [atLeaf]
  obtain ⟨left, dataS, modeS, _⟩ := enter_subword_call_effect base s site liveS pc dest
  obtain ⟨right, dataT, modeT, _⟩ := enter_subword_call_effect base t site liveT (cursor.symm.trans pc) dest
  have mode : site.mode s = site.mode t := by cases inverse <;> simp [site, subWordTransposeSite, SubWordCall.mode, cursor]
  have input : subWordBuffer s = subWordBuffer t := congrArg (· + 176#64) stack
  have relation : PublicRegisters bitslicePublicRegisters (enterSubWordCall s site) (enterSubWordCall t site) := by
    refine ⟨left.pc.trans right.pc.symm, ?_⟩
    intro r member
    simp only [bitslicePublicRegisters, List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl
    · exact left.stack.trans ((congrArg (· - 8#64) stack).trans right.stack.symm)
    · exact dataS.trans (input.trans dataT.symm)
    · exact modeS.trans (mode.trans modeT.symm)
  have leafS := bitslice_entered_literals base _ left.live (left.pc.trans atLeaf) a.literals a.workspace
  have leafT := bitslice_entered_literals base _ right.live (right.pc.trans atLeaf) b.literals b.workspace
  exact congrArg₂ List.append (subword_call_public site cursor stack liveS liveT)
    (bitslice_leaf_public_trace base relation left.live right.live (left.pc.trans atLeaf) a.branches leafS leafT
      (by rw [bitslice_entered_direction _ left.live a.workspace, bitslice_entered_direction _ right.live b.workspace,
        a.direction, b.direction]))

private theorem subword_substitution_public (base : Val) {s t : Cpu}
    (cursor : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) (liveS : s.ms = none) (liveT : t.ms = none)
    (pc : s.rip = expandPC base 0xc6) (dest : canonical (base + BitVec.ofNat 64 sboxOffset) = true)
    (span : canonicalSpan (base + BitVec.ofNat 64 sboxOffset + 125#64) ((sboxOperations.map sboxSpan).sum + 29))
    (a : SboxLeafSeparation (enterSubWordCall s .substitution)) (b : SboxLeafSeparation (enterSubWordCall t .substitution)) :
    subWordSubstituteEvents s = subWordSubstituteEvents t := by
  obtain ⟨left, dataS, _, _⟩ := enter_subword_call_effect base s .substitution liveS pc dest
  obtain ⟨right, dataT, _, _⟩ := enter_subword_call_effect base t .substitution liveT (cursor.symm.trans pc) dest
  have input : subWordBuffer s = subWordBuffer t := congrArg (· + 176#64) stack
  have relation : PublicRegisters [.rsp, .rdi] (enterSubWordCall s .substitution) (enterSubWordCall t .substitution) := by
    refine ⟨left.pc.trans right.pc.symm, ?_⟩
    intro r member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl
    · exact left.stack.trans ((congrArg (· - 8#64) stack).trans right.stack.symm)
    · exact dataS.trans (input.trans dataT.symm)
  have text : canonicalSpan ((enterSubWordCall s .substitution).rip + 125#64) ((sboxOperations.map sboxSpan).sum + 29) := by
    rw [left.pc]; exact span
  exact congrArg₂ List.append (subword_call_public .substitution cursor stack liveS liveT)
    (sbox_leaf_public_trace relation left.live right.live a b text)

set_option maxRecDepth 8192 in
theorem subword_public_trace (base : Val) {s t : Cpu} (cursor : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (liveS : s.ms = none) (liveT : t.ms = none) (pc : s.rip = expandPC base 0xb2)
    (a : SubWordAccess base s) (b : SubWordAccess base t) : subWordEvents s = subWordEvents t := by
  have pcT := cursor.symm.trans pc
  have forward := subword_transpose_public base false cursor stack liveS liveT pc a.bitslice a.forward b.forward
  have left := subword_transpose_effect base s false liveS pc a.bitslice a.returnForward a.forward
  have right := subword_transpose_effect base t false liveT pcT b.bitslice b.returnForward b.forward
  have sp := left.stack.trans (stack.trans right.stack.symm)
  have substitution := subword_substitution_public base (left.pc.trans right.pc.symm) sp left.live right.live
    left.pc a.sbox a.sboxCode a.substitution b.substitution
  have middleS := subword_substitution_effect base (subWordForward s) left.live left.pc a.sbox a.sboxCode a.returnSubstitute a.substitution
  have middleT := subword_substitution_effect base (subWordForward t) right.live right.pc b.sbox b.sboxCode b.returnSubstitute b.substitution
  have restored := middleS.stack.trans (sp.trans middleT.stack.symm)
  have inverse := subword_transpose_public base true (middleS.pc.trans middleT.pc.symm) restored middleS.live middleT.live
    middleS.pc a.bitslice a.inverse b.inverse
  exact congrArg₂ List.append (congrArg₂ List.append forward substitution) inverse

end Crypto.AES128CTR.X86_64
