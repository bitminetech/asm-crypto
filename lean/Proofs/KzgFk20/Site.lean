namespace Crypto.Kzg.Fk20

inductive Site where
  | extended
  | linear
  | roots
  | fft
  | reversal
  | compress
  deriving DecidableEq

end Crypto.Kzg.Fk20
