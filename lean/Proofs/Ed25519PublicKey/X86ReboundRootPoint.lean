import Proofs.Ed25519PublicKey.X86ReboundRootOpen
import Proofs.Ed25519PublicKey.X86ReboundExpandMatched
import Proofs.Ed25519PublicKey.X86ReboundEffects

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded decodeAt)
open Crypto.HMACSHA256.X86_64 (direct_call PermittedAccesses savedBase)
open Crypto.ARM64.Imported (address_delta)
open Crypto.Reference.SHA512Block (hashSeed)

def pointDisplacement : Val := 2640#64 - 53#64
def pointCallSite (expanded : Cpu) := run publicKeyMultiplyArgs expanded
def pointCallEntry (expanded : Cpu) := step (seedCall pointDisplacement) (pointCallSite expanded)

private theorem rootAddr (windows : Bool) (base : Val) : imageBase windows base .publicKey = base := by
  cases windows <;> simp [imageBase, x86Profile, routineExtent]

private theorem rootFetch (windows : Bool) (base : Val) (u : Cpu) :
    routineFetch windows base .publicKey u = Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage base u := by
  change Crypto.X86_64.FieldReplay.fetch seedDecode publicKeyImage (imageBase windows base .publicKey) u = _
  rw [rootAddr]

private theorem rootPointArgsDecoded :
    checkedFragment seedDecode publicKeyImage 32 publicKeyMultiplyArgs = true := by decide +kernel

private theorem rootPointCallDecoded :
    decodeAt seedDecode publicKeyImage 48 = some (seedCall pointDisplacement) := by decide +kernel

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


structure PointCallResult (base : Val) (root expanded : Cpu) (seed : Vector UInt8 32) : Prop where
  live : (pointCallEntry expanded).ms = none
  pc : (pointCallEntry expanded).rip = base + 2640#64
  stack : (pointCallEntry expanded).regs.get .rsp = root.regs.get .rsp - 256#64
  scalar : (pointCallEntry expanded).regs.get .rsi = root.regs.get .rsp - 248#64
  output : (pointCallEntry expanded).regs.get .rdi = root.regs.get .rsp - 184#64
  table : (pointCallEntry expanded).regs.get .rdx = base + 7352#64
  link : (pointCallEntry expanded).mem.readSize .q ((pointCallEntry expanded).regs.get .rsp) = base + 53#64
  destination : (pointCallEntry expanded).regs.get .rbx = root.regs.get .rsi
  bytes : ∀ i : Fin 32, (pointCallEntry expanded).mem.read
    (root.regs.get .rsp - 248#64 + BitVec.ofNat 64 i.val) = (prunedBytes (hashSeed seed))[i.val].toBitVec
  frame : ∀ i : Fin 48, (pointCallEntry expanded).mem.read (savedBase root + BitVec.ofNat 64 i.val) =
    (publicSaved root).mem.read (savedBase root + BitVec.ofNat 64 i.val)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2300000 in
theorem reboundRootPointCall {windows base auth root expanded seed}
    (entry : PublicKeyEntryMemory base auth root)
    (text : loaded publicKeyImage base expanded)
    (canonicalTarget : canonical (base + 2640#64) = true)
    (pc : expanded.rip = base + 32#64) (live : expanded.ms = none)
    (sp : expanded.regs.get .rsp = root.regs.get .rsp - 248#64)
    (dst : expanded.regs.get .rbx = root.regs.get .rsi)
    (scalar : ∀ i : Fin 32, expanded.mem.read (root.regs.get .rsp - 248#64 + BitVec.ofNat 64 i.val) =
      (prunedBytes (hashSeed seed))[i.val].toBitVec)
    (kept : ∀ i : Fin 48, expanded.mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      (publicSaved root).mem.read (savedBase root + BitVec.ofNat 64 i.val)) :
    PointCallResult base root expanded seed ∧
      Replay windows base auth expanded
        (observeScalarCode publicKeyMultiplyArgs expanded ++
          [((pointCallSite expanded).rip, seedCall pointDisplacement, seedCallAccess (pointCallSite expanded))])
        (pointCallEntry expanded) := by
  let ready := pointCallSite expanded
  have curs := pointArgsCursor expanded live
  have readyPC : ready.rip = base + 48#64 := by
    change (run publicKeyMultiplyArgs expanded).rip = _
    rw [curs.1, pc, BitVec.add_assoc]
    rfl
  have readyLive : ready.ms = none := curs.2
  have setup : SeedAccess publicKeyImage base auth expanded publicKeyMultiplyArgs :=
    fragmentPlacement_fromText (off := 32) rootPointArgsDecoded pc text entry.code
    (pointArgumentGrants auth expanded) readyLive
  have argsTrace := scalarAccessTrace setup
  have args := parentMultiplyArgs expanded live
  have area : ready.regs.get .rsp - 8#64 = root.regs.get .rsp - 256#64 := by
    rw [show ready.regs.get .rsp = _ from args.2.2.2.2.1, sp, BitVec.sub_sub]
    rfl
  have target : ready.rip + 5#64 + pointDisplacement = base + 2640#64 := by
    rw [readyPC, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have canon : canonical (ready.rip + 5#64 + pointDisplacement) = true := target ▸ canonicalTarget
  have callPlace : SeedCallPlacement publicKeyImage base auth ready 48 pointDisplacement := by
    refine ⟨readyPC, fragment_keepsText setup entry.code text, readyLive, ⟨?_, ?_⟩, canon⟩
    · rintro p ⟨j, fits, rfl⟩
      change j < 5 at fits
      rw [readyPC, BitVec.add_assoc, ← BitVec.ofNat_add]
      have extent : 53 ≤ Crypto.Keccak256.byteLength publicKeyImage := by decide +kernel
      exact entry.code.code _ (by omega)
    · intro a present p inside
      rw [seedCallAccess, List.mem_singleton] at present
      subst a
      obtain ⟨i, fits, rfl⟩ := inside
      change i < 8 at fits
      rw [area]
      exact entry.stack i (by omega)
  have called := seedCall_replays publicKeyImage base auth ready 48 pointDisplacement (by decide) rootPointCallDecoded callPlace
  have finish : Replay windows base auth ready
      [(ready.rip, seedCall pointDisplacement, seedCallAccess ready)] (pointCallEntry expanded) :=
    .step .publicKey ((rootFetch windows base _).trans called.fetched) (.direct _ called.live) called.grant (.nil _)
  have out := call_operands ready pointDisplacement readyLive canon
  have nativeEq : pointCallEntry expanded = _ := direct_call ready pointDisplacement readyLive canon
  refine ⟨⟨called.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, (rootScalar argsTrace).append finish⟩
  · rw [nativeEq]
    exact target
  · exact out.2.2.2.2.1.trans area
  · exact out.2.1.trans (args.2.1.trans sp)
  · rw [show (pointCallEntry expanded).regs.get .rdi = _ from out.1, show ready.regs.get .rdi = _ from args.1, sp]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  · rw [show (pointCallEntry expanded).regs.get .rdx = _ from out.2.2.1, show ready.regs.get .rdx = _ from args.2.2.1, pc, BitVec.add_assoc]
    rfl
  · have word : (pointCallEntry expanded).mem.readSize .q ((pointCallEntry expanded).regs.get .rsp) =
        ready.rip + 5#64 := called.returnWord
    rw [word, readyPC, BitVec.add_assoc]
    rfl
  · exact out.2.2.2.1.trans (args.2.2.2.1.trans dst)
  · intro i
    let addr := root.regs.get .rsp - 248#64 + BitVec.ofNat 64 i.val
    have pivot : root.regs.get .rsp - 248#64 = root.regs.get .rsp - 256#64 + 8#64 := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have gap : 8 ≤ (addr - (ready.regs.get .rsp - 8#64)).toNat := by
      rw [area]
      change 8 ≤ (root.regs.get .rsp - 248#64 + BitVec.ofNat 64 i.val -
        (root.regs.get .rsp - 256#64)).toNat
      rw [pivot, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
      omega
    exact (congrArg (fun mem : Mem => mem.read addr) out.2.2.2.2.2).trans
      ((Crypto.X86_64.counter_frame _ _ _ _ gap).trans
        ((congrArg (fun mem : Mem => mem.read addr) args.2.2.2.2.2).trans (scalar i)))

  · intro i
    let p := savedBase root + BitVec.ofNat 64 i.val
    have baseOff : savedBase root = root.regs.get .rsp - 256#64 + 208#64 := by
      simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    have gap : 8 ≤ (p - (ready.regs.get .rsp - 8#64)).toNat := by
      rw [area]
      change 8 ≤ (savedBase root + BitVec.ofNat 64 i.val - (root.regs.get .rsp - 256#64)).toNat
      rw [baseOff, BitVec.add_assoc, address_delta]
      exact (show ∀ j : Fin 48, 8 ≤ (208#64 + BitVec.ofNat 64 j.val).toNat by decide +kernel) i
    exact (congrArg (fun mem : Mem => mem.read p) out.2.2.2.2.2).trans
      ((Crypto.X86_64.counter_frame _ _ _ _ gap).trans
        ((congrArg (fun mem : Mem => mem.read p) args.2.2.2.2.2).trans (kept i)))

end Crypto.Ed25519.PublicKey.X86_64.Rebound
