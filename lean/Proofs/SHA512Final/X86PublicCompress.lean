import Proofs.SHA512Final.X86Functional
import Proofs.SHA512Final.X86PublicPrefix
import Proofs.SHA512Blocks.X86OrdinaryFinalCompressTrace

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64.Caller
open Crypto.SHA512Blocks.X86_64 (addresses code constants frame link snapshot returned Subcall authority)
open Crypto.SHA512CallerRebindImage.X86_64 (final)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside)

structure BlocksAuthority (base : Val) (rights : Authority) (s : Cpu) : Prop where
  imageRead : ∀ p, (blockImage base).Contains p → rights.readable p
  blocksExec : ∀ p, (Region.mk (base + 288#64) 1135).Contains p → rights.executable p

set_option maxRecDepth 8192 in
theorem block_authority {base a s input core} (entry : ReturnEntry base a s input)
    (rights : BlocksAuthority base a s) (site : BlocksSite base s core) :
    AuthorityFlows (Crypto.SHA512Blocks.X86_64.authority core (snapshot core 1#64)) a := by
  let c := context s
  let w := stack s
  let image := blockImage base
  have stateAt : (addresses core).hashRegion = regionSlice c 0 64 := by
    change (⟨core.regs.get .rdi, 64⟩ : Region) = ⟨s.regs.get .rdi + 0#64, 64⟩
    rw [site.state, BitVec.add_zero]
  have dataAt : (addresses core).dataRegion 1#64 = regionSlice c 72 128 :=
    congrArg (fun p : Val => Region.mk p 128) site.data
  have wCount (u : Val) : u - 56#64 = u - 760#64 + 704#64 := by bv_omega
  have countAt : (addresses core).countRegion = regionSlice w 704 8 :=
    congrArg (fun p : Val => Region.mk p 8) (site.count.trans (wCount _))
  have textAt : Crypto.SHA512Blocks.X86_64.code core = regionSlice image 288 1135 :=
    congrArg (fun p : Val => Region.mk p 1135) site.pc
  have tableAt : constants core = regionSlice image 1424 640 := by
    unfold constants regionSlice
    rw [site.pc, BitVec.add_assoc]
    rfl
  have frameAt : frame core = regionSlice w 0 696 := by
    unfold frame Crypto.Poly1305.X86_64.callerStack regionSlice
    rw [site.stack, BitVec.sub_sub, BitVec.sub_sub]
    change (⟨s.regs.get .rsp - 760#64, 696⟩ : Region) = ⟨w.base + 0#64, 696⟩
    rw [BitVec.add_zero]
    rfl
  have wLink (u : Val) : u - 64#64 = u - 760#64 + 696#64 := by bv_omega
  have linkAt : Crypto.SHA512Blocks.X86_64.link core = regionSlice w 696 8 :=
    congrArg (fun p : Val => Region.mk p 8) (site.stack.trans (wLink _))
  have inContext (off n : Nat) (bound : off + n ≤ 200) (p : Val)
      (h : (regionSlice c off n).Contains p) : (context s).Contains p :=
    regionSlice_inside c off n entry.contextValid bound p h
  have inStack (off n : Nat) (bound : off + n ≤ 760) (p : Val)
      (h : (regionSlice w off n).Contains p) : (stack s).Contains p :=
    regionSlice_inside w off n entry.stackValid bound p h
  have inImage (off n : Nat) (bound : off + n ≤ 2064) (p : Val)
      (h : (regionSlice image off n).Contains p) : (blockImage base).Contains p :=
    regionSlice_inside image off n entry.imageValid bound p h
  refine ⟨?_, ?_, fun p h => rights.blocksExec p
    ((congrArg (fun q : Val => (Region.mk q 1135).Contains p) site.pc).mp h)⟩
  · intro p inside
    change (_ ∨ _ ∨ _ ∨ _ ∨ _) ∨ (_ ∨ _) at inside
    rcases inside with (data | count | text | table | ret) | (state | scratch)
    · exact (entry.contextRead p (inContext 72 128 (by decide) p (dataAt ▸ data))).2
    · exact (entry.stackRead p (inStack 704 8 (by decide) p (countAt ▸ count))).2
    · exact rights.imageRead p (inImage 288 1135 (by decide) p (textAt ▸ text))
    · exact rights.imageRead p (inImage 1424 640 (by decide) p (tableAt ▸ table))
    · exact (entry.stackRead p (inStack 696 8 (by decide) p (linkAt ▸ ret))).2
    · exact (entry.contextRead p (inContext 0 64 (by decide) p (stateAt ▸ state))).2
    · exact (entry.stackRead p (inStack 0 696 (by decide) p (frameAt ▸ scratch))).2
  · intro p inside
    rcases inside with state | scratch
    · exact (entry.contextWrite p (inContext 0 64 (by decide) p (stateAt ▸ state))).2
    · exact (entry.stackWrite p (inStack 0 696 (by decide) p (frameAt ▸ scratch))).2

private theorem bufferArgsView (s : Cpu) (live : s.ms = none) :
    let out := digestBuffers s
    out.ms = none ∧ out.rip = s.rip + 6#64 ∧ out.regs.get .rsp = s.regs.get .rsp := by
  simp (config := {decide := true}) [digestBuffers, finalCompressArgs, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg,
    Regs.get_set_ne, BitVec.add_assoc]

private theorem shortArgs_observed {s t : Cpu} (aliveS : s.ms = none) (aliveT : t.ms = none)
    (pc : s.rip = t.rip) (stack : s.regs.get .rsp = t.regs.get .rsp) :
    blockObservation shortArgs s = blockObservation shortArgs t := by
  simp (config := {decide := true}) [shortArgs, storeCount, pointCount, blockObservation,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, aliveS, aliveT, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.setRip,
    Cpu.writeOperand, Cpu.setReg, Cpu.writeMem, Cpu.getReg, Ea.addr, Ea.offset, pc, stack]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2800000 in
theorem digest_call_matched {base s t u v x y a b extra}
    (left : ReturnEntry base a s x) (right : ReturnEntry base b t y)
    (rightsS : BlocksAuthority base a s) (rightsT : BlocksAuthority base b t)
    (pub : PublicEntry s t x y)
    (liveS : u.ms = none) (liveT : v.ms = none) (pc : u.rip = v.rip)
    (sp : u.regs.get .rsp = v.regs.get .rsp)
    (ds : FinalDigestDispatch base a s u extra)
    (dt : FinalDigestDispatch base b t v extra)
    (subS : Subcall (digestCore extra u) 1#64) (subT : Subcall (digestCore extra v) 1#64) :
    ∃ events,
      LinkedReplay base a u events (returned 1 (digestCore extra u)) ∧
      LinkedReplay base b v events (returned 1 (digestCore extra v)) ∧
      events.length ≤ 10100 := by
  let coreS := digestCore extra u
  let coreT := digestCore extra v
  obtain ⟨_, argsS, argsT, nArgs⟩ := matchedFragment (final_fetch base) ds.buffers dt.buffers
    (ordinaryTwoMoves_observed .rdi .rbx .rsi .r12 liveS liveT pc)
  have buffS := bufferArgsView u liveS
  have buffT := bufferArgsView v liveT
  have argPC := buffS.2.1.trans ((congrArg (· + 6#64) pc).trans buffT.2.1.symm)
  have argSP := buffS.2.2.trans (sp.trans buffT.2.2.symm)
  obtain ⟨_, countS, countT, nCount⟩ := matchedFragment (final_fetch base) ds.countArgs dt.countArgs
    (shortArgs_observed buffS.1 buffT.1 argPC argSP)
  have prepS := singleton_count_prepared (digestBuffers u) buffS.1
  have prepT := singleton_count_prepared (digestBuffers v) buffT.1
  have jumpSP := prepS.2.2.1.trans (argSP.trans prepT.2.2.1.symm)
  have fit : digestCallOffset extra < 2^64 := by cases extra <;> decide +kernel
  obtain ⟨_, callS, callT, nCall⟩ := matchedCall (final_fetch base) ds.call dt.call
    fit (digestCallChecked extra) jumpSP
  have corePC := ds.geometry.pc.trans dt.geometry.pc.symm
  have coreSP := ds.geometry.stack.trans ((congrArg (fun p : Val => p - 64#64) pub.stack).trans dt.geometry.stack.symm)
  have input := ds.geometry.data.trans ((congrArg (fun p : Val => p + 72#64) pub.ctx).trans dt.geometry.data.symm)
  have state := ds.geometry.state.trans (pub.ctx.trans dt.geometry.state.symm)
  have count := ds.geometry.count.trans ((congrArg (fun p : Val => p - 56#64) pub.stack).trans dt.geometry.count.symm)
  obtain ⟨_, events, runS, runT, cost⟩ := subS.publicTrace subT ⟨⟨corePC, coreSP, input⟩, state⟩ count
  have rightRun : BlockReplay coreT.rip (authority coreT (snapshot coreT 1#64)) coreT _ events (returned 1 coreT) :=
    corePC ▸ runT
  have one := linkedCompressor runS ds.geometry.pc (block_authority left rightsS ds.geometry)
  have two := linkedCompressor rightRun dt.geometry.pc (block_authority right rightsT dt.geometry)
  refine ⟨_, ((argsS.append countS).append callS).append one, ((argsT.append countT).append callT).append two, ?_⟩
  have buffers : (finalCompressArgs.take 2).length = 2 := by decide +kernel
  have prepare : shortArgs.length = 2 := by decide +kernel
  change events.length ≤ 10040 at cost
  simp only [List.length_append, nArgs, nCount, nCall, buffers, prepare]
  omega

end Crypto.SHA512Final.X86_64
