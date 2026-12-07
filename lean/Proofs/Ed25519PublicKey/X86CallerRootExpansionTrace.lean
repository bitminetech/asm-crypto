import Proofs.Ed25519PublicKey.X86CallerRootExpansion
import Proofs.Ed25519PublicKey.X86CallerSHAWrapperTrace
import Proofs.Ed25519PublicKey.X86ExpandObservations

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

private theorem rootSHASp {windows base auth s seed} (caller : RootExpansionResources windows base auth s)
    (data : CallerHashSeed windows s seed) :
    (expandSHAEntry windows (publicExpandEntry s)).regs.get .rsp = s.regs.get .rsp - 384#64 := by
  rw [data.data.stack, (publicKeyExpandEntry_fromMemory caller.routine.final.copy.update.init.expand.top).stack,
    BitVec.sub_sub]
  rfl

set_option maxRecDepth 32768 in
theorem rootSHA_traceMatch {windows base a b s t seedS seedT}
    (left : RootExpansionResources windows base a s) (right : RootExpansionResources windows base b t)
    (dataS : CallerHashSeed windows s seedS) (dataT : CallerHashSeed windows t seedT)
    (gs : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (gt : CallerGeometry (x86Profile windows) base (t.regs.get .rsp) (t.regs.get .rdi) (t.regs.get .rsi))
    (rootSP : s.regs.get .rsp = t.regs.get .rsp) :
    SeedWrapperPublicMatch (expandSHAEntry windows (publicExpandEntry s)) (expandSHAEntry windows (publicExpandEntry t)) := by
  let cs := rootSHA_compression left dataS gs
  let ct := rootSHA_compression right dataT gt
  have padS := rootSHA_padding left
  have padT := rootSHA_padding right
  have bs := callerSHAEmitPrefix left.routine dataS gs padS left.initial cs
  have bt := callerSHAEmitPrefix right.routine dataT gt padT right.initial ct
  have es := publicKeySHA_emitFromCompression left.routine dataS gs padS left.readStack left.writeStack left.initial cs
  have et := publicKeySHA_emitFromCompression right.routine dataT gt padT right.readStack right.writeStack right.initial ct
  have fs := publicKeySHA_finalReturned left.routine.final dataS gs cs bs es
  have ft := publicKeySHA_finalReturned right.routine.final dataT gt ct bt et
  exact callerWrapper_traceMatch (callerWrapper_cursors left.routine.final dataS gs)
    (callerWrapper_cursors right.routine.final dataT gt)
    ((rootSHASp left dataS).trans ((congrArg (· - 384#64) rootSP).trans (rootSHASp right dataT).symm))
    (callerFinal_traceMatch bs bt cs ct es et rootSP) (fs.link.trans ft.link.symm)
    (fs.stack.trans ((congrArg (· - 648#64) rootSP).trans ft.stack.symm))

private theorem publicExpand_base (windows : Bool) (base : Val) :
    imageBase windows base .expand = base + 1040#64 := (expandOffsets windows base).1.symm

set_option maxRecDepth 32768 in
theorem rootExpand_placement {windows base auth s seed}
    (resources : RootExpansionResources windows base auth s)
    (geometry : CallerGeometry (x86Profile windows) base (s.regs.get .rsp) (s.regs.get .rdi) (s.regs.get .rsi))
    (rights : ScopedAuthority (publicKeyScope windows base s) auth)
    (seedBytes : ∀ j : Fin 32, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 j.val) = seed[j.val].toBitVec)
    (expanded : CallerExpandResult windows base auth s seed) :
    Nonempty (ExpandPlacement windows (imageBase windows base .expand) auth (publicExpandEntry s)) := by
  let m := resources.routine.final.copy.update.init.expand
  have pre := publicKeyExpandPrefix_placement m
  have data := publicKeyHash_seedFromCaller m geometry rights seedBytes
  obtain ⟨hash⟩ := rootSHA_placement resources data geometry
  obtain ⟨⟨clamp⟩, ⟨ret⟩⟩ := expanded.suffix
  have shaBase : imageBase windows base .expand + hashOffset windows = imageBase windows base .sha512 := by
    rw [publicExpand_base]
    exact (expandOffsets windows base).2
  have before : ExpandPrefixPlacement windows (imageBase windows base .expand) auth (publicExpandEntry s) :=
    (expandOffsets windows base).1 ▸ pre
  exact ⟨⟨before.save, before.header, before.payload, before.args, before.call, shaBase.symm ▸ hash, clamp, ret⟩⟩

set_option maxRecDepth 32768 in
theorem rootExpand_traceMatch {windows base a b s t seedS seedT}
    (left : RootExpansionResources windows base a s) (right : RootExpansionResources windows base b t)
    (ls : CallerExpandResult windows base a s seedS) (lt : CallerExpandResult windows base b t seedT)
    (hash : SeedWrapperPublicMatch (expandSHAEntry windows (publicExpandEntry s)) (expandSHAEntry windows (publicExpandEntry t)))
    (stack : s.regs.get .rsp = t.regs.get .rsp) (seedAddresses : s.regs.get .rdi = t.regs.get .rdi) :
    ExpandPublicMatch windows (publicExpandEntry s) (publicExpandEntry t) := by
  have xs := publicKeyExpandEntry_fromMemory left.routine.final.copy.update.init.expand.top
  have xt := publicKeyExpandEntry_fromMemory right.routine.final.copy.update.init.expand.top
  have ds := expandPrefix_control (publicExpandEntry s) xs.live
  have dt := expandPrefix_control (publicExpandEntry t) xt.live
  have pc := xs.pc.trans xt.pc.symm
  have sp := xs.stack.trans ((congrArg (· - 256#64) stack).trans xt.stack.symm)
  have frame := congrArg (· - 120#64) sp
  have seed := xs.seed.trans (seedAddresses.trans xt.seed.symm)
  exact ⟨pc, sp,
    ds.savedPC.trans ((congrArg (· + 14#64) pc).trans dt.savedPC.symm),
    ds.savedStack.trans (frame.trans dt.savedStack.symm),
    ds.headerPC.trans ((congrArg (· + 43#64) pc).trans dt.headerPC.symm),
    ds.headerStack.trans (frame.trans dt.headerStack.symm),
    ds.headerSource.trans (seed.trans dt.headerSource.symm),
    ds.payloadPC.trans ((congrArg (· + 78#64) pc).trans dt.payloadPC.symm),
    ds.readyStack.trans (frame.trans dt.readyStack.symm), hash,
    ls.clampPC.trans lt.clampPC.symm,
    ls.clampDest.trans ((congrArg (· - 248#64) stack).trans lt.clampDest.symm),
    ls.restorePC.trans lt.restorePC.symm, ls.restoreSP.trans (frame.trans lt.restoreSP.symm)⟩

end Crypto.Ed25519.PublicKey.X86_64
