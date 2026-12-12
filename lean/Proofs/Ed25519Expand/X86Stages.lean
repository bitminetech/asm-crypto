import Proofs.Ed25519Expand.X86Images
import Proofs.SHA512Block.X86SeedWrapper

namespace Crypto.Ed25519.Expand.X86_64

open X86
open Crypto.SHA512Block.X86_64 (MachineSeedAccess)

abbrev ExpandAccess (windows : LinkProfile) := MachineSeedAccess expandDecode (expandImage windows)

def expandSaved (s : Cpu) := run expandSave s
def expandHeader (s : Cpu) := run expandDescriptorHeader (expandSaved s)
def expandPayload (s : Cpu) := run expandDescriptorPayload (expandHeader s)
def expandCallSite (s : Cpu) := run expandHashArgs (expandPayload s)
def expandSHAEntry (windows : LinkProfile) (s : Cpu) := step (expandCall windows) (expandCallSite s)

end Crypto.Ed25519.Expand.X86_64
