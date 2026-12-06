import Proofs.Ed25519PublicKey.X86CallerExpand

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (direct_call)

private theorem pointArgsCursor (s : Cpu) (live : s.ms = none) :
    let u := run publicKeyMultiplyArgs s
    u.rip = s.rip + 16#64 ∧ u.ms = none := by
  simp only [publicKeyMultiplyArgs, run, List.foldl_cons, List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl]
  rw [step_lea .q .rsi _ (by exact live) rfl]
  rw [step_lea .q .rdx _ (by exact live) rfl]
  simp [BitVec.add_assoc, live]

private theorem pointArgsMemory (s : Cpu) (live : s.ms = none) :
    (run publicKeyMultiplyArgs s).mem = s.mem := by
  simp only [publicKeyMultiplyArgs, run, List.foldl_cons, List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl]
  rw [step_lea .q .rsi _ (by exact live) rfl]
  rw [step_lea .q .rdx _ (by exact live) rfl]

private theorem pointArgsRBX (s : Cpu) (live : s.ms = none) :
    (run publicKeyMultiplyArgs s).regs.get .rbx = s.regs.get .rbx := by
  simp only [publicKeyMultiplyArgs, run, List.foldl_cons, List.foldl_nil]
  rw [step_lea .q .rdi _ live rfl]
  rw [step_lea .q .rsi _ (by exact live) rfl]
  rw [step_lea .q .rdx _ (by exact live) rfl]
  simp (config := {decide := true}) [Regs.get_set_ne]

private theorem pointArgumentGrants (auth : Authority) (s : Cpu) :
    observedDataGrants auth publicKeyMultiplyArgs s := by
  refine ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩

private theorem publicExpandedShape (windows : Bool) (s : Cpu) :
    publicExpanded windows s = expandReturned windows (publicExpandEntry s) := rfl

private theorem publicPointReadyShape (windows : Bool) (s : Cpu) :
    publicMultiplyReady windows s = run publicKeyMultiplyArgs (publicExpanded windows s) := rfl

private theorem publicPointCallShape (windows : Bool) (s : Cpu) :
    publicMultiplyEntry windows s = step (seedCall publicMultiplyDisplacement) (publicMultiplyReady windows s) := rfl

private theorem rootAddr (windows : Bool) (base : Val) :
    imageBase windows base .publicKey = base := by
  cases windows <;> simp [imageBase, x86Profile, routineExtent]

structure CallerPointDispatch (windows : Bool) (base : Val) (auth : Authority) (root : Cpu) : Prop where
  path : LinkedPath windows base auth root (publicMultiplyEntry windows root)
  code : loaded pointMulImage (base + 2624#64) (publicMultiplyEntry windows root)
  live : (publicMultiplyEntry windows root).ms = none
  pc : (publicMultiplyEntry windows root).rip = base + 2624#64
  stack : (publicMultiplyEntry windows root).regs.get .rsp = root.regs.get .rsp - 256#64
  scalar : (publicMultiplyEntry windows root).regs.get .rsi = root.regs.get .rsp - 248#64
  output : (publicMultiplyEntry windows root).regs.get .rdi = root.regs.get .rsp - 184#64
  table : (publicMultiplyEntry windows root).regs.get .rdx = base + 7336#64
  returnPC : (publicMultiplyEntry windows root).mem.readSize .q ((publicMultiplyEntry windows root).regs.get .rsp) =
    base + 53#64
  scalarMemory : ∀ j : Fin 32, (publicMultiplyEntry windows root).mem.read
    (root.regs.get .rsp - 248#64 + BitVec.ofNat 64 j.val) =
      (publicExpanded windows root).mem.read (root.regs.get .rsp - 248#64 + BitVec.ofNat 64 j.val)
  savedOutput : (publicMultiplyEntry windows root).regs.get .rbx = root.regs.get .rsi
  rootFrame : ∀ i : Fin 48, (publicMultiplyEntry windows root).mem.read
    (Crypto.HMACSHA256.X86_64.savedBase root + BitVec.ofNat 64 i.val) =
      (publicExpanded windows root).mem.read (Crypto.HMACSHA256.X86_64.savedBase root + BitVec.ofNat 64 i.val)
  args : PublicAccess base auth (publicExpanded windows root) publicKeyMultiplyArgs
  call : SeedCallPlacement publicKeyImage base auth (publicMultiplyReady windows root) 48 publicMultiplyDisplacement

attribute [local irreducible] publicExpandEntry expandReturned publicExpanded publicMultiplyReady publicMultiplyEntry

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem publicKeyPoint_dispatch {windows base auth root seed}
    (c : PublicKeyEntryMemory base auth root) (expanded : CallerExpandResult windows base auth root seed)
    (point : loaded pointMulImage (base + 2624#64) root) (code : CodeAuthority pointMulImage (base + 2624#64) auth) :
    CallerPointDispatch windows base auth root := by
  let parent := publicExpanded windows root
  let ready := publicMultiplyReady windows root
  let entered := publicMultiplyEntry windows root
  have parentEq : parent = expandReturned windows (publicExpandEntry root) := publicExpandedShape windows root
  have parPC : parent.rip = base + 32#64 := by rw [parentEq]; exact expanded.pc
  have parSP : parent.regs.get .rsp = root.regs.get .rsp - 248#64 := by rw [parentEq]; exact expanded.stack
  have parLive : parent.ms = none := by rw [parentEq]; exact expanded.live
  have prior : LinkedPath windows base auth root parent := by rw [parentEq]; exact expanded.path
  obtain ⟨_, p⟩ := prior
  have loadedParent := p.keepsText c.text c.code
  have cursor := pointArgsCursor parent parLive
  have preparedPC : ready.rip = base + 48#64 := by
    rw [show ready = _ from publicPointReadyShape windows root, cursor.1, parPC, BitVec.add_assoc]
    rfl
  have preparedLive : ready.ms = none := by rw [show ready = _ from publicPointReadyShape windows root]; exact cursor.2
  have args : SeedAccess publicKeyImage base auth parent publicKeyMultiplyArgs :=
    fragmentPlacement_fromText (off := 32) (by decide +kernel) parPC loadedParent c.code
      (pointArgumentGrants auth parent) cursor.2
  have observed := SeedPath.fragment args
  have actualReady : ready = run publicKeyMultiplyArgs parent := publicPointReadyShape windows root
  have fetched (u : Cpu) :
      Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage base u = routineFetch windows base .publicKey u := by
    change Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage base u =
      Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage (imageBase windows base .publicKey) u
    rw [rootAddr]
  have preparedPath : LinkedPath windows base auth root ready :=
    LinkedPath.trans ⟨_, p⟩ (actualReady.symm ▸ LinkedPath.fromScalar (routine := .publicKey) fetched observed)
  let arg := parentMultiplyArgs parent parLive
  have area : ready.regs.get .rsp - 8#64 = root.regs.get .rsp - 256#64 := by
    rw [actualReady, arg.2.2.2.2.1, parSP, BitVec.sub_sub]
    rfl
  have branch : ready.rip + 5#64 + publicMultiplyDisplacement = base + 2624#64 := by
    rw [preparedPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canonicalTarget : canonical (ready.rip + 5#64 + publicMultiplyDisplacement) = true := by
    rw [branch]
    simpa only [BitVec.add_zero] using (code.code 0 (by decide +kernel)).1
  have assembly : SeedCallPlacement publicKeyImage base auth ready 48 publicMultiplyDisplacement := by
    obtain ⟨_, pre⟩ := preparedPath
    refine ⟨preparedPC, pre.keepsText c.text c.code, preparedLive, ⟨?_, ?_⟩, canonicalTarget⟩
    · rintro p ⟨j, fit, eq⟩
      change j < 5 at fit
      subst p
      rw [preparedPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply c.code.code
      have extent : 53 ≤ Crypto.Keccak256.byteLength publicKeyImage := by decide +kernel
      omega
    · intro a member p within
      unfold seedCallAccess at member
      rw [List.mem_singleton] at member
      subst a
      obtain ⟨j, bound, pos⟩ := within
      change j < 8 at bound
      subst p
      rw [area]
      exact c.stack j (by omega)
  have call := seedCall_replays publicKeyImage base auth ready 48 publicMultiplyDisplacement (by decide)
    publicKey_decodes.2.2.2.2.1 assembly
  have enteredShape : entered = step (seedCall publicMultiplyDisplacement) ready := publicPointCallShape windows root
  have all : LinkedPath windows base auth root entered :=
    preparedPath.trans (enteredShape.symm ▸ LinkedPath.fromCall (routine := .publicKey) fetched call)
  have stable (p : Cpu) (r : Val) (live : p.ms = none) (canon : canonical (p.rip + 5#64 + r) = true) :
      (step (seedCall r) p).ms = none ∧ (step (seedCall r) p).rip = p.rip + 5#64 + r := by
    rw [show step (seedCall r) p = _ from direct_call p r live canon]
    exact ⟨live, rfl⟩
  have actual := stable ready publicMultiplyDisplacement preparedLive canonicalTarget
  have registers := call_operands ready publicMultiplyDisplacement preparedLive canonicalTarget
  have newText : loaded pointMulImage (base + 2624#64) entered := by
    obtain ⟨_, phase⟩ := all
    exact phase.keepsText point code
  refine ⟨all, newText, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, args, assembly⟩
  · rw [publicPointCallShape]; exact actual.1
  · rw [publicPointCallShape, actual.2, branch]
  · rw [publicPointCallShape, registers.2.2.2.2.1, area]
  · rw [publicPointCallShape, registers.2.1, actualReady, arg.2.1, parSP]
  · rw [publicPointCallShape, registers.1, actualReady, arg.1, parSP]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [publicPointCallShape, registers.2.2.1, actualReady, arg.2.2.1, parPC, BitVec.add_assoc]
    rfl
  · rw [publicPointCallShape, call.returnWord, preparedPC, BitVec.add_assoc]
    rfl

  · intro j
    rw [publicPointCallShape, show step (seedCall publicMultiplyDisplacement) ready = _ from
      direct_call ready publicMultiplyDisplacement preparedLive canonicalTarget]
    change (ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) (ready.rip + 5#64)).read _ = _
    have separate : 8 ≤ (root.regs.get .rsp - 248#64 + BitVec.ofNat 64 j.val -
        (ready.regs.get .rsp - 8#64)).toNat := by
      rw [area]
      have delta : root.regs.get .rsp - 248#64 = (root.regs.get .rsp - 256#64) + 8#64 := by
        rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
        rfl
      rw [delta, BitVec.add_assoc, Crypto.ARM64.Imported.address_delta,
        ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := j.isLt; omega)]
      omega
    rw [Crypto.X86_64.counter_frame _ _ _ _ separate, actualReady, pointArgsMemory parent parLive]

  · have preserved : parent.regs.get .rbx = (publicExpandEntry root).regs.get .rbx := by
      rw [parentEq]
      exact expanded.saved 0
    rw [publicPointCallShape, registers.2.2.2.1, actualReady, pointArgsRBX parent parLive, preserved]
    exact (publicKeyExpandEntry_fromMemory c).output

  · intro i
    rw [publicPointCallShape, show step (seedCall publicMultiplyDisplacement) ready = _ from
      direct_call ready publicMultiplyDisplacement preparedLive canonicalTarget]
    change (ready.mem.writeSize .q (ready.regs.get .rsp - 8#64) (ready.rip + 5#64)).read _ = _
    have position : Crypto.HMACSHA256.X86_64.savedBase root = root.regs.get .rsp - 256#64 + 208#64 := by
      simp only [Crypto.HMACSHA256.X86_64.savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have gap : 8 ≤ (Crypto.HMACSHA256.X86_64.savedBase root + BitVec.ofNat 64 i.val -
        (ready.regs.get .rsp - 8#64)).toNat := by
      rw [area, position, BitVec.add_assoc, Crypto.ARM64.Imported.address_delta,
        ← show BitVec.ofNat 64 208 = 208#64 from rfl, ← BitVec.ofNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      omega
    rw [Crypto.X86_64.counter_frame _ _ _ _ gap, actualReady, pointArgsMemory parent parLive]

end Crypto.Ed25519.PublicKey.X86_64
