import Proofs.Ed25519PublicKey.X86ReboundRootExpandFrame
import Proofs.Ed25519PublicKey.X86ReboundRootPoint

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (seedCall seedCallAccess)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Reference.SHA512Block (hashSeed)

theorem Replay.keepsText {windows base auth s out events program address}
    (path : Replay windows base auth s events out)
    (text : loaded program address s) (grants : CodeAuthority program address auth) :
    loaded program address out := by
  intro i inside
  change UInt8.ofBitVec (out.mem.read (address + BitVec.ofNat 64 i)) = _
  exact (congrArg UInt8.ofBitVec (path.keepsReadOnly _ (grants.separate _ (grants.code i inside).2))).trans
    (text i inside)

private theorem pointArgs_observed {s t : Cpu} (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none) :
    observeScalarCode publicKeyMultiplyArgs s = observeScalarCode publicKeyMultiplyArgs t ∧
    (pointCallSite s).rip = (pointCallSite t).rip := by
  simp (config := {decide := true}) [observeScalarCode, pointCallSite, publicKeyMultiplyArgs, run,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, step,
    Cpu.stopped, ls, lt, Cpu.setRip, Cpu.setReg, pc]

private theorem pointCall_observed {s t : Cpu} (pc : s.rip = t.rip) (sp : s.regs.get .rsp = t.regs.get .rsp)
    (ls : s.ms = none) (lt : t.ms = none) :
    ([( (pointCallSite s).rip, seedCall pointDisplacement, seedCallAccess (pointCallSite s))] : List Event) =
      [((pointCallSite t).rip, seedCall pointDisplacement, seedCallAccess (pointCallSite t))] := by
  have stack := (parentMultiplyArgs s ls).2.2.2.2.1.trans
    (sp.trans (parentMultiplyArgs t lt).2.2.2.2.1.symm)
  change (pointCallSite s).regs.get .rsp = (pointCallSite t).regs.get .rsp at stack
  simp only [(pointArgs_observed pc ls lt).2, seedCallAccess, stack]

private theorem pointTraceCount (s : Cpu) : (observeScalarCode publicKeyMultiplyArgs s).length = 3 := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem reboundRootThroughPoint_matched {windows base auth s t seedS seedT}
    (a : CallerExpandMemory windows base auth s) (b : CallerExpandMemory windows base auth t)
    (first : ExpandAdmission windows base auth (publicExpandEntry s) seedS)
    (second : ExpandAdmission windows base auth (publicExpandEntry t) seedT)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (seedAddress : s.regs.get .rdi = t.regs.get .rdi)
    (pointTarget : canonical (base + 2640#64) = true) :
    ∃ events outS outT, Replay windows base auth s events (pointCallEntry outS) ∧
      Replay windows base auth t events (pointCallEntry outT) ∧ PointCallResult base s outS seedS ∧
      PointCallResult base t outT seedT ∧ events.length ≤ 25300 := by
  obtain ⟨head, enteredS, enteredT, countHead⟩ :=
    reboundRootExpand_matchedEntry a.top b.top a.top.start b.top.start stack a.top.live b.top.live a.top.expandCanonical
  have viewS := publicKeyExpandEntry_fromMemory a.top
  have viewT := publicKeyExpandEntry_fromMemory b.top
  have guardedStack := viewS.stack.trans ((congrArg (· - 256#64) stack).trans viewT.stack.symm)
  have guardedSeed := viewS.seed.trans (seedAddress.trans viewT.seed.symm)
  obtain ⟨middle, outS, outT, expandedS, expandedT, proofS, proofT, countMid⟩ :=
    reboundExpand_matched first second guardedStack guardedSeed
  have prefixS := enteredS.append expandedS
  have prefixT := enteredT.append expandedT
  have cursorS := proofS.link.trans (rootExpandLink a.top)
  have cursorT := proofT.link.trans (rootExpandLink b.top)
  have stackCut (p : Val) : p - 256#64 + 8#64 = p - 248#64 := by
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have returnedStackS := proofS.stack.trans ((congrArg (· + 8#64) viewS.stack).trans (stackCut _))
  have returnedStackT := proofT.stack.trans ((congrArg (· + 8#64) viewT.stack).trans (stackCut _))
  have pushS := reboundRootPointCall (windows := windows) a.top (prefixS.keepsText a.top.text a.top.code)
    pointTarget cursorS proofS.live returnedStackS ((proofS.saved ⟨0, by decide⟩).trans viewS.output)
    (fun i => (congrArg (fun p => outS.mem.read (p + BitVec.ofNat 64 i.val)) viewS.scalar.symm).trans (proofS.scalar i)) (reboundExpand_keepsRootSave a.top first proofS)
  have pushT := reboundRootPointCall (windows := windows) b.top (prefixT.keepsText b.top.text b.top.code)
    pointTarget cursorT proofT.live returnedStackT ((proofT.saved ⟨0, by decide⟩).trans viewT.output)
    (fun i => (congrArg (fun p => outT.mem.read (p + BitVec.ofNat 64 i.val)) viewT.scalar.symm).trans (proofT.scalar i)) (reboundExpand_keepsRootSave b.top second proofT)
  have pc := cursorS.trans cursorT.symm
  have sp := returnedStackS.trans ((congrArg (· - 248#64) stack).trans returnedStackT.symm)
  have matched := congrArg₂ List.append (pointArgs_observed pc proofS.live proofT.live).1
    (pointCall_observed pc sp proofS.live proofT.live)
  have pushT' := Eq.mpr (congrArg (fun es => Replay windows base auth outT es (pointCallEntry outT)) matched) pushT.2
  exact ⟨_, _, _, prefixS.append pushS.2, prefixT.append pushT', pushS.1, pushT.1, by
    simp only [List.length_append, pointTraceCount, List.length_singleton]
    omega⟩

end Crypto.Ed25519.PublicKey.X86_64.Rebound
