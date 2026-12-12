import Proofs.KzgFrPow.X86SetupPath
import Proofs.KzgFrPow.X86ScanAndRounds

namespace Crypto.Kzg.FrPow.X86_64

open X86 Crypto.Baseline
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.Kzg.FrInverse (encodeValue)
open EthLib.Cryptography.Bls (Fr)

def answer (s : Cpu) : Nat := encodeValue (Fr.powNat (originalFr s) (exponentAt s).value)
def afterBody (s : Cpu) := bodyOutput (exponentAt s) (initialized s)
def callerBodyEvents (s : Cpu) := bodyEvents (exponentAt s) (initialized s)

theorem exponent_fits_words (s : Cpu) : (exponentAt s).value < 2^256 :=
  limbs_fit (readLimbs s.mem (exponentInput s).base)

theorem Invocation.body {base : Val} (c : Invocation base) :
    BodyResult base c.borrowed.authority (exponentAt c.cpu) (initialized c.cpu) (afterBody c.cpu) (originalFr c.cpu) :=
  c.initial_resources.body c.setup_pointers.scanPC c.setup_pointers.scanIndex (exponent_fits_words c.cpu)
    (originalFr c.cpu) c.setup_values.2 c.setup_values.1

end Crypto.Kzg.FrPow.X86_64
