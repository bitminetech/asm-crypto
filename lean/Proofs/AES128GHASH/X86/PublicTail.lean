import Proofs.AES128GHASH.X86.PublicBlocks

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (copyByte copySteps copy_done)

private theorem setup_check : checkFragment 0x3a setupTail = true := by decide +kernel
private theorem select_empty (s : Cpu) : dataTrace selectTail s = [] := rfl

private theorem select_check : checkFragment 0x53 selectTail = true := by decide +kernel

private theorem execute_copies (s : Cpu) (n : Nat) : execute (List.replicate n copyByte) s = copySteps s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ', execute_append_public, ih]
    rfl

set_option maxRecDepth 8192 in
theorem tail_public {base : Val} {a b : Authority} {s t outS outT : Cpu}
    {eventsS eventsT : List Event} (pcS : s.rip = base + 0x2b#64) (pcT : t.rip = base + 0x2b#64)
    (targets : TargetAddresses base) (liveS : s.ms = none) (liveT : t.ms = none)
    (dfS : s.flags.df = false) (dfT : t.flags.df = false)
    (stack : s.regs.get .rsp = t.regs.get .rsp) (src : s.regs.get .rdx = t.regs.get .rdx)
    (n : Nat) (nonzero : 0 < n) (short : n < 16)
    (lenS : count s = BitVec.ofNat 64 n) (lenT : count t = BitVec.ofNat 64 n)
    (apart : ∀ i < n, 16 ≤ (s.regs.get .rdx + BitVec.ofNat 64 i - s.regs.get .rsp).toNat)
    (left : Replay base a s (tailCode n) eventsS outS)
    (right : Replay base b t (tailCode n) eventsT outT) : eventsS = eventsT := by
  have size (u : Cpu) (h : count u = BitVec.ofNat 64 n) : (count u).toNat = n := by
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have nz (u : Cpu) (h : (count u).toNat = n) : count u ≠ 0#64 := by
    intro z
    rw [z] at h
    change 0 = n at h
    omega
  have sizeS := size s lenS
  have sizeT := size t lenT
  have neS := nz s sizeS
  have neT := nz t sizeT
  have apartT : ∀ i < n, 16 ≤ (t.regs.get .rdx + BitVec.ofNat 64 i - t.regs.get .rsp).toNat := by
    simpa only [src, stack] using apart
  obtain ⟨gateS, restS, gJoinS, gS, afterGS⟩ := left.split (front := emptyGate ++ fullGate) (back := setupTail ++ List.replicate (n + 1) copyByte ++ selectTail ++ block_code)
  obtain ⟨gateT, restT, gJoinT, gT, afterGT⟩ := right.split (front := emptyGate ++ fullGate) (back := setupTail ++ List.replicate (n + 1) copyByte ++ selectTail ++ block_code)
  have sameGates := guards_public pcS pcT targets liveS liveT neS neT gS gT
  rw [guards_code_run] at afterGS afterGT
  obtain ⟨clearS, _, clearJoinS, cS, afterCS⟩ := afterGS.split (front := setupTail) (back := List.replicate (n + 1) copyByte ++ selectTail ++ block_code)
  obtain ⟨clearT, _, clearJoinT, cT, afterCT⟩ := afterGT.split (front := setupTail) (back := List.replicate (n + 1) copyByte ++ selectTail ++ block_code)
  obtain ⟨pcGS, gFrameS⟩ := guards_effect pcS targets liveS neS
  obtain ⟨pcGT, gFrameT⟩ := guards_effect pcT targets liveT neT
  rw [sizeS, if_neg (by omega)] at pcGS
  rw [sizeT, if_neg (by omega)] at pcGT
  have sameClearData : dataTrace setupTail (guards s) = dataTrace setupTail (guards t) := by
    rw [setup_trace _ gFrameS.live, setup_trace _ gFrameT.live, gFrameS.regs, gFrameT.regs, stack]
  have sameClear := fragment_public setup_check (pcGS.trans pcGT.symm) sameClearData cS cT
  have fS := setup_tail_effect (guards s) gFrameS.live
  have fT := setup_tail_effect (guards t) gFrameT.live
  let u := execute setupTail (guards s)
  let v := execute setupTail (guards t)
  have pU : u.rip = v.rip := by rw [fS.pc, fT.pc, pcGS, pcGT]
  have sU : u.regs.get .rsi = s.regs.get .rdx := fS.source.trans (congrArg (fun r : Regs => r.get .rdx) gFrameS.regs)
  have sV : v.regs.get .rsi = t.regs.get .rdx := fT.source.trans (congrArg (fun r : Regs => r.get .rdx) gFrameT.regs)
  have dU : u.regs.get .rdi = s.regs.get .rsp := fS.dest.trans (congrArg (fun r : Regs => r.get .rsp) gFrameS.regs)
  have dV : v.regs.get .rdi = t.regs.get .rsp := fT.dest.trans (congrArg (fun r : Regs => r.get .rsp) gFrameT.regs)
  have nU : u.regs.get .rcx = BitVec.ofNat 64 n :=
    (fS.regs .rcx (by decide) (by decide)).trans ((congrArg (fun r : Regs => r.get .rcx) gFrameS.regs).trans lenS)
  have nV : v.regs.get .rcx = BitVec.ofNat 64 n :=
    (fT.regs .rcx (by decide) (by decide)).trans ((congrArg (fun r : Regs => r.get .rcx) gFrameT.regs).trans lenT)
  have dfU : u.flags.df = false := fS.df.trans (gFrameS.direction.trans dfS)
  have dfV : v.flags.df = false := fT.df.trans (gFrameT.direction.trans dfT)
  simp only [List.append_assoc] at afterCS afterCT
  obtain ⟨copiesS, _, copyJoinS, copyS, afterCopyS⟩ := afterCS.split (front := List.replicate (n + 1) copyByte) (back := selectTail ++ block_code)
  obtain ⟨copiesT, _, copyJoinT, copyT, afterCopyT⟩ := afterCT.split (front := List.replicate (n + 1) copyByte) (back := selectTail ++ block_code)
  have sameCopies := rep_public pU (sU.trans (src.trans sV.symm)) (dU.trans (stack.trans dV.symm))
    (nU.trans nV.symm) fS.live fT.live dfU dfV copyS copyT
  rw [execute_copies] at afterCopyS afterCopyT
  have apartU : ∀ i < n, n ≤ (u.regs.get .rsi + BitVec.ofNat 64 i - u.regs.get .rdi).toNat := by
    intro i hi
    rw [sU, dU]
    exact Nat.le_trans (by omega) (apart i hi)
  have apartV : ∀ i < n, n ≤ (v.regs.get .rsi + BitVec.ofNat 64 i - v.regs.get .rdi).toNat := by
    intro i hi
    rw [sV, dV]
    exact Nat.le_trans (by omega) (apartT i hi)
  obtain ⟨selectS, blockS, selJoinS, selS, mainS⟩ := afterCopyS.split (front := selectTail) (back := block_code)
  obtain ⟨selectT, blockT, selJoinT, selT, mainT⟩ := afterCopyT.split (front := selectTail) (back := block_code)
  have pCopyS := (copy_done u n fS.live dfU nU (by omega) apartU).1
  have pCopyT := (copy_done v n fT.live dfV nV (by omega) apartV).1
  have sameSelect := fragment_public select_check (pCopyS.trans ((congrArg (· + 2#64) pU).trans pCopyT.symm))
    ((select_empty _).trans (select_empty _).symm) selS selT
  have sepS : ∀ i < n, 16 ≤ ((guards s).regs.get .rdx + BitVec.ofNat 64 i - (guards s).regs.get .rsp).toNat := by
    simpa only [gFrameS.regs] using apart
  have sepT : ∀ i < n, 16 ≤ ((guards t).regs.get .rdx + BitVec.ofNat 64 i - (guards t).regs.get .rsp).toNat := by
    simpa only [gFrameT.regs] using apartT
  have padS := pad_tail_effect (guards s) gFrameS.live (gFrameS.direction.trans dfS) n short
    ((congrArg (fun r : Regs => r.get .rcx) gFrameS.regs).trans lenS) sepS
  have padT := pad_tail_effect (guards t) gFrameT.live (gFrameT.direction.trans dfT) n short
    ((congrArg (fun r : Regs => r.get .rcx) gFrameT.regs).trans lenT) sepT
  have blockPC : (padTail (guards s) n).rip = base + 0x5b#64 := by rw [padS.pc, pcGS, BitVec.add_assoc]; rfl
  have blockEqual : (padTail (guards t) n).rip = (padTail (guards s) n).rip := by rw [padS.pc, padT.pc, pcGS, pcGT]
  have blockSrc : (padTail (guards s) n).regs.get .rdx = (padTail (guards t) n).regs.get .rdx := by
    rw [padS.source, padT.source, gFrameS.regs, gFrameT.regs, stack]
  have sameBlock := block_public blockPC blockEqual targets.product blockSrc mainS mainT
  rw [gJoinS, gJoinT, clearJoinS, clearJoinT, copyJoinS, copyJoinT, selJoinS, selJoinT,
    sameGates, sameClear, sameCopies, sameSelect, sameBlock]

theorem execute_tail_code (s : Cpu) (n : Nat) : execute (tailCode n) s = runTailCycle s n := by
  unfold tailCode runTailCycle padTail
  simp only [execute_append_public, execute_block_code, execute_copies]
  rfl

theorem execute_body_code (s : Cpu) : execute (bodyCode (count s).toNat) s = runBody s := by
  unfold bodyCode runBody
  rw [execute_append_public, execute_full_program]
  split <;> simp_all only [execute_tail_code, if_false]
  rfl

#print axioms tail_public
end AES128GHASH.X86_64
