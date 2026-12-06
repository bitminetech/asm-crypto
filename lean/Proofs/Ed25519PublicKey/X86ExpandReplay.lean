import Proofs.Ed25519PublicKey.X86ExpandImages
import Proofs.SHA512Block.X86SeedWrapper

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (MachineSeedPath MachineSeedAccess SeedCallPlacement MachineSeedCallView
  machineSeedCall_replays SeedWrapperPlacement SeedWrapperExecution seedWrapper_replays wrapperReturned)

abbrev ExpandPath (windows : Bool) := MachineSeedPath expandDecode (expandImage windows)
abbrev ExpandAccess (windows : Bool) := MachineSeedAccess expandDecode (expandImage windows)

def expandSaved (s : Cpu) := X86.run expandSave s
def expandHeader (s : Cpu) := X86.run expandDescriptorHeader (expandSaved s)
def expandPayload (s : Cpu) := X86.run expandDescriptorPayload (expandHeader s)
def expandCallSite (s : Cpu) := X86.run expandHashArgs (expandPayload s)
def expandSHAEntry (windows : Bool) (s : Cpu) := step (expandCall windows) (expandCallSite s)
def expandDigest (windows : Bool) (s : Cpu) := wrapperReturned (expandSHAEntry windows s)
def expandClamped (windows : Bool) (s : Cpu) := X86.run expandClamp (expandDigest windows s)
def expandReturned (windows : Bool) (s : Cpu) := X86.run expandRestore (expandClamped windows s)

structure ExpandPlacement (windows : Bool) (base : Val) (authority : Authority) (s : Cpu) where
  save : ExpandAccess windows base authority s expandSave
  header : ExpandAccess windows base authority (expandSaved s) expandDescriptorHeader
  payload : ExpandAccess windows base authority (expandHeader s) expandDescriptorPayload
  arguments : ExpandAccess windows base authority (expandPayload s) expandHashArgs
  hashCall : SeedCallPlacement (expandImage windows) base authority (expandCallSite s) 84 (hashOffset windows - 89#64)
  wrapper : SeedWrapperPlacement (base + hashOffset windows) authority (expandSHAEntry windows s)
  clamp : ExpandAccess windows base authority (expandDigest windows s) expandClamp
  ret : ExpandAccess windows base authority (expandClamped windows s) expandRestore

structure ExpandExecution (windows : Bool) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  prepare : ExpandPath windows base authority s (expandCallSite s)
  call : MachineSeedCallView expandDecode (expandImage windows) base authority (expandCallSite s) (expandSHAEntry windows s)
    (hashOffset windows - 89#64)
  hash : SeedWrapperExecution (base + hashOffset windows) authority (expandSHAEntry windows s)
  ret : ExpandPath windows base authority (expandDigest windows s) (expandReturned windows s)

attribute [local irreducible] X86.run wrapperReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem expand_replays (windows : Bool) (base : Val) (authority : Authority) (s : Cpu)
    (place : ExpandPlacement windows base authority s) : ExpandExecution windows base authority s := by
  have save := MachineSeedPath.fragment place.save
  have header := MachineSeedPath.fragment place.header
  have payload := MachineSeedPath.fragment place.payload
  have args := MachineSeedPath.fragment place.arguments
  have call := machineSeedCall_replays expandDecode (expandImage windows) base authority (expandCallSite s) 84
    (hashOffset windows - 89#64) (by decide) (expand_decodes windows).2.2.2.2.1 place.hashCall
  have hash := seedWrapper_replays (base + hashOffset windows) authority (expandSHAEntry windows s) place.wrapper
  have update := MachineSeedPath.fragment place.clamp
  have ret := MachineSeedPath.fragment place.ret
  exact ⟨save.trans (header.trans (payload.trans args)), call, hash, update.trans ret⟩

end Crypto.Ed25519.PublicKey.X86_64
