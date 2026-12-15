import Proofs.BlsSkToPk.X86Compress
import Proofs.BlsSkToPk.X86Secret
import Proofs.BlsG1Mul.X86StandardAmbient

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

namespace Crypto.BlsSkToPk.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64.Linked (Family LinkedReplay)

def secretBase (base : Val) := base + BitVec.ofInt 64 Crypto.BlsSkToPk.Image.x86SecretDelta
def mulBase (base : Val) := base + BitVec.ofInt 64 Crypto.BlsSkToPk.Image.x86MultiplyDelta
def compressBase (base : Val) := base + BitVec.ofInt 64 Crypto.BlsSkToPk.Image.x86CompressDelta

inductive Part where
  | main
  | secret
  | multiply (i : Crypto.BlsG1Mul.Standard.X86_64.Image)
  | compress (i : Crypto.BlsG1Compress.X86_64.Image)

def family (base : Val) (affine : Cpu) : Family Part where
  bytes
    | .main => Crypto.BlsSkToPk.Image.x86Instructions
    | .secret => Crypto.BlsSecretKey.X86_64.instructions
    | .multiply i => (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).bytes i
    | .compress i => (Crypto.BlsG1Compress.X86_64.linked (compressBase base) affine).bytes i
  address
    | .main => base
    | .secret => secretBase base
    | .multiply i => (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).address i
    | .compress i => (Crypto.BlsG1Compress.X86_64.linked (compressBase base) affine).address i
  decoder
    | .main => Crypto.P256.PointMul.X86_64.decodeChunk
    | .secret => Crypto.BlsSecretKey.X86_64.decodeChunk
    | .multiply i => (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).decoder i
    | .compress i => (Crypto.BlsG1Compress.X86_64.linked (compressBase base) affine).decoder i
  form
    | .main => (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).form .main
    | .secret => Crypto.BlsFpNeg.X86_64.LocalForm
    | .multiply i => (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).form i
    | .compress i => (Crypto.BlsG1Compress.X86_64.linked (compressBase base) affine).form i
  observes
    | .main => (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).observes .main
    | .secret => Crypto.BlsFpNeg.X86_64.localAccesses
    | .multiply i => (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).observes i
    | .compress i => (Crypto.BlsG1Compress.X86_64.linked (compressBase base) affine).observes i
  observes_overlay := by
    intro r s mem op
    cases r with
    | main => exact (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).observes_overlay .main s mem op
    | secret => exact Crypto.BlsFpNeg.X86_64.localAccesses_overlay s mem op
    | multiply i => exact (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).observes_overlay i s mem op
    | compress i => exact (Crypto.BlsG1Compress.X86_64.linked (compressBase base) affine).observes_overlay i s mem op
  memory_effect := by
    intro r op form s other data live observed reads
    cases r with
    | main => exact (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).memory_effect (r := .main) form s other data live observed reads
    | secret => exact Crypto.BlsFpNeg.X86_64.local_memory_effect op s other data form live observed reads
    | multiply i => exact (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).memory_effect (r := i) form s other data live observed reads
    | compress i => exact (Crypto.BlsG1Compress.X86_64.linked (compressBase base) affine).memory_effect (r := i) form s other data live observed reads
  platform := by
    intro r op form s live
    cases r with
    | main => exact (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).platform (r := .main) form s live
    | secret => exact Crypto.BlsFpNeg.X86_64.LocalForm.platform form s live
    | multiply i => exact (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)).platform (r := i) form s live
    | compress i => exact (Crypto.BlsG1Compress.X86_64.linked (compressBase base) affine).platform (r := i) form s live

theorem embed_secret {base : Val} {affine : Cpu} {a : Authority} {s t : Cpu} {events ops}
    (run : Crypto.X86_64.FieldReplay.Replay Crypto.BlsSecretKey.X86_64.decodeChunk
      Crypto.BlsSecretKey.X86_64.instructions (secretBase base) a s ops events t) :
    LinkedReplay (family base affine) a s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form seen grants rest ih =>
    exact LinkedReplay.step (family := family base affine) (r := .secret) live fetched form seen grants ih

theorem embed_multiply {base : Val} {affine : Cpu} {a : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (Crypto.BlsG1Mul.Standard.X86_64.family (mulBase base)) a s events t) : LinkedReplay (family base affine) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op data tail live fetched form seen grants step ih =>
    exact LinkedReplay.step (family := family base affine) (r := .multiply image) live fetched form seen grants ih

theorem embed_compress {base : Val} {affine : Cpu} {a : Authority} {s t : Cpu} {events}
    (run : LinkedReplay (Crypto.BlsG1Compress.X86_64.linked (compressBase base) affine) a s events t) : LinkedReplay (family base affine) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before after image op data tail live fetched form seen grants step ih =>
    exact LinkedReplay.step (family := family base affine) (r := .compress image) live fetched form seen grants ih

end Crypto.BlsSkToPk.X86_64
