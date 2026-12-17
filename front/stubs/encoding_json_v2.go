package json

import jsonv1 "encoding/json"

type Options = jsonv1.Options
func Marshal(in any, opts ...Options) ([]byte, error) {
	return jsonv1.Marshal(in)
}
func Unmarshal(in []byte, out any, opts ...Options) error {
	return jsonv1.Unmarshal(in, out)
}
